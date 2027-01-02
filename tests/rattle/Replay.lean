import Lean
import X86.Cycle
import X86User.Exec.PlainHost
import X86User.Exec.SystemRegs

open Lean X86

structure X87Input where
  st : Array Nat
  fcw : Nat
  fsw : Nat
  tags : Nat
  deriving FromJson

structure Vectors where
  ymmh : Array Nat
  fs : Nat
  gs : Nat
  deriving FromJson

structure EvexInput where
  zmm : Array Nat
  masks : Array Nat
  deriving FromJson

structure Input where
  rip : Nat
  gpr : Array Nat
  xmm : Array Nat
  flags : Nat
  data : Array Nat
  ret : Nat
  dataPerm : Nat
  stackPerm : Nat
  mxcsr : Nat
  vectors : Vectors
  x87 : X87Input
  evex : Option EvexInput
  deriving FromJson

structure Observation where
  rip : Option Nat
  fault : Option String
  data : Option (Array Nat)
  stack : Option (Array Nat)
  deriving FromJson

structure Case where
  id : String
  bytes : Array Nat
  start : Input
  expected : Observation
  chip : String
  single : Bool
  avx512Features : Nat
  projectFault : Bool
  deriving FromJson

structure Request where
  fixture : Case
  manual : Bool := false
  deriving FromJson

structure Result where
  id : String
  status : String
  rip : Nat
  gpr : List Nat
  xmm : List Nat
  ymmh : List Nat
  zmm : List Nat
  masks : List Nat
  fs : Nat
  gs : Nat
  flags : Nat
  mxcsr : Nat
  st : List Nat
  fcw : Nat
  fsw : Nat
  tags : Nat
  fop : Nat
  fip : Nat
  fdp : Nat
  data : List Nat
  stack : List Nat
  steps : Nat
  faultAddress : Option Nat
  deriving ToJson

private def codeBase := 0x100000
private def codeStart := 0x100100
private def dataBase := 0x200000
private def stackBase := 0x300000
private def stackEnd := 0x301000
private def stackTop := stackEnd - 8

private def chipOf : String → Except String Chip
  | "zen4" => .ok .zen4
  | "zen3" => .ok .zen3
  | "skylake" => .ok .skylake
  | "cascadeLake" => .ok .cascadeLake
  | "iceLake" => .ok .iceLake
  | "sapphireRapids" => .ok .sapphireRapids
  | "emeraldRapids" => .ok .emeraldRapids
  | "zen5" => .ok .zen5
  | "graniteRapids" => .ok .graniteRapids
  | name => .error s!"unknown CPU profile {name}"

private def cpuFor (chip : Chip) (avx512 : Nat) : CpuModel :=
  let base := X86.User.plainCpu (.measured chip) 0
  let extra := base.vendor.chipFeatures ++
    [.fsgsbase, .aes, .pclmulqdq, .sha, .adx, .osxsave] ++
    (if chip == .zen3 then [] else [.gfni, .vaes, .vpclmulqdq]) ++
    (if chip == .graniteRapids || chip == .zen5 then [.avxVnni] else [])
  let extended : List (Nat × Feature) :=
    [(12, .avx512f), (13, .avx512dq), (14, .avx512cd), (15, .avx512bw), (16, .avx512vl)]
  { base with features := fun f => base.has f || extra.contains f ||
      extended.any fun (bit, feature) => avx512.testBit bit && f == feature }

private def inputRegs (chip : Chip) (i : Input) : Regs :=
  let host := X86.User.plainHost 0 (.measured chip)
  let settings := host.config
  let sys := { settings.systemRegs 0 with
    cr4.fsgsbase := true
    xcr0.opmask := i.evex.isSome
    xcr0.zmmHi256 := i.evex.isSome
    xcr0.hi16Zmm := i.evex.isSome
  }
  let x87 := {
    X87.initial with
    reg := Table.ofFn fun r => Bits.ofNat 80 (i.x87.st[r.toNat]!)
    control := X87Control.ofBits (Bits.ofNat 16 i.x87.fcw)
    status := X87Status.ofBits (Bits.ofNat 16 i.x87.fsw)
  }
  let user : UserRegs := {
    gpr := Table.ofFn fun r => Bits.ofNat 64 (i.gpr[r.number]?.getD 0)
    rip := Bits.ofNat 64 i.rip
    flags := Flags.ofBits (Bits.ofNat 64 i.flags)
    systemFlags := SystemFlags.ofBits 0x202#64
    es := .null 0#2
    cs := .flatCode64 (.ofBits 0x33#16) 3#2
    ss := .flatData (.ofBits 0x2b#16) 3#2
    ds := .null 0#2
    fs := { Segment.null 0#2 with base := Bits.ofNat 64 i.vectors.fs }
    gs := { Segment.null 0#2 with base := Bits.ofNat 64 i.vectors.gs }
    vec := Table.ofFn fun r => Bits.ofNat 512 (match i.evex with
      | some state => state.zmm[r.toNat]!
      | none => (i.vectors.ymmh[r.toNat]?.getD 0 <<< 128) + i.xmm[r.toNat]?.getD 0)
    mask := Table.ofFn fun r => Bits.ofNat 64 (match i.evex with
      | some state => state.masks[r.number.toNat]!
      | none => 0)
    x87 := x87.withShortTags (Bits.ofNat 8 i.x87.tags)
    mxcsr := Mxcsr.ofBits (Bits.ofNat 32 i.mxcsr)
    tiles := .initial
    pkru := 0#32
    ssp := 0#64
  }
  { user := user, system := sys, hidden := .initial }

private def memory (c : Case) : Contents :=
  .ofFn fun a =>
    Bits.ofNat 8 (
      if a >= codeBase && a < codeBase + pageBytes then
        if a < codeStart then 0xcc else c.bytes[a - codeStart]?.getD 0xcc
      else if a >= dataBase && a < dataBase + pageBytes then
        c.start.data[a - dataBase]?.getD 0
      else if a >= stackTop && a < stackEnd then c.start.ret >>> (8 * (a - stackTop))
      else 0)

private def translate (i : Input) (a : Bits 64) (access : Access) : Translation :=
  let address := a.toNat
  let page := address / pageBytes * pageBytes
  let perm := if page == codeBase then 5 else
    if page == dataBase then i.dataPerm else
    if page == stackBase then i.stackPerm else 0
  let allow := match access.kind with
    | .read => perm.testBit 0
    | .write => perm.testBit 1
    | .execute => perm.testBit 2
    | _ => false
  if allow then .ok address else .pageFault (if perm == 0 then .notPresent else .permissions)

private structure RunState where
  regs : Regs
  mem : Contents
  steps : Nat := 0

private structure Next where
  state : RunState
  status : String
  faultAddress : Option Nat := none

private def faultName (e : X86.Exception) : String :=
  match e with
  | .pageFault _ a _ =>
    if a.isFetch then "Fetch" else if a.stores then "Store" else "Load"
  | .divideError => "Divide"
  | .generalProtection _ => "#GP"
  | .stackFault _ => "#SS"
  | .invalidOpcode => "#UD"
  | .x87Error => "#MF"
  | .simdError => "#XM"
  | .alignmentCheck _ => "#AC"
  | _ => s!"exception {e.vector.toNat}"

private def addressOf : X86.Exception → Option Nat
  | .pageFault a _ _ => some a.toNat
  | _ => none

private def advance (req : Request) (profile : Profile) (initial : RunState)
    (prog : Prog Regs) : Next :=
  let rec go (fuel : Nat) (s : RunState) (p : Prog Regs) : Next :=
    match fuel with
    | 0 => ⟨s, "limit: request fuel", none⟩
    | fuel + 1 =>
      match p with
      | .ret regs => ⟨{s with regs}, "ok", none⟩
      | .exit (.raise e) => ⟨s, faultName e, addressOf e⟩
      | .exit (.stuck why) =>
        let reason := match why with
          | .instruction => "instruction"
          | .memory => "memory"
          | .system => "system"
          | .staleCode => "stale code"
          | .controlBlock => "control block"
        ⟨s, "limit: Rattle stuck on " ++ reason, none⟩
      | .exit _ => ⟨s, "limit: non-instruction exit", none⟩
      | .ask q k =>
        match q with
        | .any _ => go fuel s (k 0)
        | .choice d =>
          match profile d with
          | .never => go fuel s (k false)
          | .always => go fuel s (k true)
          | .may =>
            let preferFree := req.manual && (match d with | .free _ => true | _ => false)
            go fuel s (k preferFree)
        | .translate la acc => go fuel s (k (translate req.fixture.start la acc))
        | .fetch loc => go fuel s (k (some (loc.map s.mem.get)))
        | .load loc => go fuel s (k (s.mem.read (8 * loc.length) loc))
        | .store _ bytes => go fuel {s with mem := s.mem.write bytes} (k ())
        | .rmw _ loc f =>
          let old := s.mem.read (8 * loc.length) loc
          go fuel {s with mem := s.mem.write (loc.place (f old))} (k old)
        | .persist f => go fuel {s with regs := f s.regs} (k ())
        | .fence _ => go fuel s (k ())
        | .changeTlb .dropFailedWalks => go fuel s (k ())
        | .platform (.readMsr _) => go fuel s (k none)
        | .virt (.isRam _) => go fuel s (k true)
        | _ => ⟨s, "limit: external machine request", none⟩
  go 100000 initial prog

private def run (req : Request) (chip : Chip) : Next :=
  let cpu := cpuFor chip req.fixture.avx512Features
  let profile := cpu.profile (if req.manual then .manual else .measured chip)
  let rec go (fuel : Nat) (s : RunState) : Next :=
    match fuel with
    | 0 => ⟨s, "limit: instruction fuel", none⟩
    | fuel + 1 =>
      let i := req.fixture
      let address := s.regs.rip.toNat
      let stop := i.expected.fault.isNone && i.expected.rip == some address
      let atBreakpoint := address >= codeBase && address < codeBase + pageBytes &&
        s.mem.get address == 0xcc#8
      if (i.single && s.steps != 0) || (!i.single && (stop || atBreakpoint)) then
        ⟨s, "ok", none⟩
      else
        let next := advance req profile {s with steps := s.steps + 1}
          (Sem.run instructionCycle cpu s.regs)
        if next.status == "ok" then go fuel next.state
        else if i.projectFault then { next with state.regs.rip := s.regs.rip }
        else next
  go 3000 { regs := inputRegs chip req.fixture.start, mem := memory req.fixture }

private def result (c : Case) (n : Next) : Result :=
  let r := n.state.regs
  let m := n.state.mem
  let dataSize := (c.expected.data.getD #[]).size
  let stackSize := (c.expected.stack.getD #[]).size
  let vec := (List.range 32).map fun j => r.vec.get (Bits.ofNat 5 j)
  {
    id := c.id
    status := n.status
    rip := r.rip.toNat
    gpr := (List.range 16).map fun j => (r.gpr.get (Gpr.ofNumber j)).toNat
    xmm := (vec.take 16).map fun v => (v.slice 0 128).toNat
    ymmh := (vec.take 16).map fun v => (v.slice 128 128).toNat
    zmm := vec.map Bits.toNat
    masks := (List.range 8).map fun j => (r.mask.get ⟨Bits.ofNat 3 j⟩).toNat
    fs := r.fs.base.toNat
    gs := r.gs.base.toNat
    flags := r.flags.toBits.toNat
    mxcsr := r.mxcsr.toBits.toNat
    st := (List.range 8).map fun j => (r.x87.reg.get (Bits.ofNat 3 j)).toNat
    fcw := r.x87.control.toBits.toNat
    fsw := r.x87.statusWord.toNat
    tags := r.x87.shortTags.toNat
    fop := r.x87.lastOpcode.toNat
    fip := r.x87.lastIp.toNat
    fdp := r.x87.lastData.toNat
    data := (List.range' dataBase dataSize).map fun j => (m.get j).toNat
    stack := (List.range' (stackEnd - stackSize) stackSize).map fun j => (m.get j).toNat
    steps := n.state.steps
    faultAddress := n.faultAddress
  }

private def evaluate (line : String) : Except String Json := do
  let request : Request ← Json.parse line >>= fromJson?
  let chip ← chipOf request.fixture.chip
  pure (toJson (result request.fixture (run request chip)))

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match evaluate line with
    | .ok value => output.putStrLn value.compress
    | .error error => throw (IO.userError error)
    output.flush
