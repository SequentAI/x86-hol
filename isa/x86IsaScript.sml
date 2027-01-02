(* x86-64 64-bit-mode user-level integer and vector instructions, after the
   Intel 64 and IA-32 Architectures Software Developer's Manual, Volume 2
   (instruction set reference). The decoder recognizes the supported forms.
   Other encodings are rejected. *)
Theory x86Isa
Ancestors words list alist arithmetic integer x86Sha x86Aes x86Fp binary_ieee machine_ieee
          binary64 binary64Flags binary64Arith binary32 binary32Flags binary32Arith
          binary16 binary16Flags binary16Convert binary80 byte x86X87Arith x86X87Image
Libs wordsLib numLib

val () = numLib.temp_prefer_num ();

Datatype:
  perm = <| read : bool; write : bool; execute : bool |>
End

(* The six arithmetic status flags of RFLAGS. *)
Datatype:
  eflags = <| CF : bool; PF : bool; AF : bool; ZF : bool; SF : bool; OF : bool |>
End

Type word80 = ``:80 word``

Datatype:
  x87_save_context = <|
    last_instruction : (word64 # word11) option;
    last_operand : word64 option;
    restored_selectors : word16 # word16
  |>
End

Datatype:
  x87_state = <|
    st : 'f;
    top : word3;
    fcw : word16;
    fsw : word16;
    tags : word8;
    fip : word64;
    fdp : word64;
    fop : word11;
    save_context : x87_save_context
  |>
End

Definition x87_init_def:
  x87_init st =
    x87_state st 0w 0x037Fw 0w 0w 0w 0w 0w
      <| last_instruction := NONE; last_operand := NONE; restored_selectors := (0w, 0w) |>
End

(* FSW bits 13:11 come from TOP. Tags use physical register order, with 1
   for a nonempty register. *)
Definition x87_status_word_def:
  x87_status_word x = (x.fsw && 0xC7FFw) || (w2w x.top << 11)
End

Datatype:
  x86_machine = <|
    regs : 'g;
    xmm : 'x;
    ymmh : 'x;
    fs_base : word64;
    gs_base : word64;
    rip : word64;
    flags : eflags;
    df : bool;
    mxcsr : word32;
    x87 : 'f x87_state;
    mem : 'm;
    perms : 'p;
    zmmh : 'z;
    zmm16 : 'zext;
    opmask : 'zmask
  |>
End

Theorem x86_machine_size_MAP:
  ∀f1 f2 f3 f4 f5 f6 f7 f8 x.
    x86_machine_size (λv. v) (λv. v) (λv. v) (λv. v)
                     (λv. v) (λv. v) (λv. v) (λv. v)
      (x86_machineMAP f1 f2 f3 f4 f5 f6 f7 f8 x) =
    x86_machine_size f1 f2 f3 f4 f5 f6 f7 f8 x
Proof
  rpt gen_tac >> Cases_on `x` >>
  PURE_REWRITE_TAC [DB.fetch "-" "x86_machineMAP_thm"] >>
  PURE_REWRITE_TAC [DB.fetch "-" "x86_machine_size_def"] >>
  simp_tac bool_ss [DB.fetch "-" "x87_state_size_MAP"]
QED

(* Registers are numbered as in ModRM/REX: 0 RAX, 1 RCX, 2 RDX, 3 RBX,
   4 RSP, 5 RBP, 6 RSI, 7 RDI, 8..15 R8..R15; and 0..15 XMM0..XMM15, the
   REX bit giving the high half. *)
Type x86_state = ``:(word3 -> word80, word4 -> word64, word64 -> word8,
                     word64 -> perm, word4 -> word128, word4 -> 256 word,
                     word4 -> 512 word, word3 -> word64) x86_machine``

Datatype:
  x86_storage = <|
    get_reg : 'g -> word4 -> word64;
    put_reg : word4 -> word64 -> 'g -> 'g;
    get_xmm : 'x -> word4 -> word128;
    put_xmm : word4 -> word128 -> 'x -> 'x;
    get_st : 'f -> word3 -> word80;
    put_st : word3 -> word80 -> 'f -> 'f;
    get_byte : 'm -> word64 -> word8;
    put_byte : word64 -> word8 -> 'm -> 'm;
    get_perm : 'p -> word64 -> perm;
    get_zmmh : 'z -> word4 -> 256 word;
    put_zmmh : word4 -> 256 word -> 'z -> 'z;
    zero_zmmh : 'z;
    get_zmm16 : 'zext -> word4 -> 512 word;
    put_zmm16 : word4 -> 512 word -> 'zext -> 'zext;
    get_opmask : 'zmask -> word3 -> word64;
    put_opmask : word3 -> word64 -> 'zmask -> 'zmask
  |>
End

Definition functional_storage_def:
  functional_storage = <|
    get_reg := (λf (r:word4). f r);
    put_reg := (λ(r:word4) (v:word64) f. (r =+ v) f);
    get_xmm := (λf (r:word4). f r);
    put_xmm := (λ(r:word4) (v:word128) f. (r =+ v) f);
    get_st := (λf (r:word3). f r);
    put_st := (λ(r:word3) (v:word80) f. (r =+ v) f);
    get_byte := (λf (a:word64). f a);
    put_byte := (λ(a:word64) (v:word8) f. (a =+ v) f);
    get_perm := (λf (a:word64). f a);
    get_zmmh := (λf (r:word4). f r);
    put_zmmh := (λ(r:word4) (v:256 word) f. (r =+ v) f);
    zero_zmmh := (λ(r:word4). (0w:256 word));
    get_zmm16 := (λf (r:word4). f r);
    put_zmm16 := (λ(r:word4) (v:512 word) f. (r =+ v) f);
    get_opmask := (λf (r:word3). f r);
    put_opmask := (λ(r:word3) (v:word64) f. (r =+ v) f)
  |>
End

(* Operand width: byte, word (66 prefix), doubleword, quadword (REX.W). *)
Datatype:
  size = S8 | S16 | S32 | S64
End

(* CPU-defined choices for behavior that varies across processors.
   NONE keeps the model fail-closed with Fault Unsupported. *)
Datatype:
  x86_cpu = <|
    bit_scan_zero : bool -> size -> word64 -> word64 option;
    shld16_over : bool -> word16 -> word16 -> word8 -> word16 option;
    bswap16 : word16 -> word16 option;
    rcp32 : word32 -> word32 option;
    rsqrt32 : word32 -> word32 option;
    pause_rexb : bool option;
    fsin : word16 -> word80 -> (word80 # word16 # bool) option;
    fcos : word16 -> word80 -> (word80 # word16 # bool) option;
    fsincos : word16 -> word80 -> (word80 # word80 # word16 # bool) option;
    fptan : word16 -> word80 -> (word80 # word80 # word16 # bool) option;
    fpatan : word16 -> word80 -> word80 -> (word80 # word16 # bool) option;
    f2xm1 : word16 -> word80 -> (word80 # word16 # bool) option;
    fyl2x : word16 -> word80 -> word80 -> (word80 # word16 # bool) option;
    fyl2xp1 : word16 -> word80 -> word80 -> (word80 # word16 # bool) option;
    fprem_partial : bool -> word80 -> word80 -> word80 option;
    fbld_invalid : word80 -> word80 option;
    x87_save_pointers : x87_image_format -> bool -> x87_pointers -> x87_save_context -> x87_pointers option;
    x87_save_selectors : x87_image_format -> bool -> x87_pointers -> x87_save_context -> (word16 # word16) option;
    mxcsr_mask : word32 option;
    sha_unaligned : sha_op -> bool option
  |>
End

Definition default_cpu_def:
  default_cpu = <|
    bit_scan_zero := K (K (K (NONE : word64 option)));
    shld16_over := K (K (K (K (NONE : word16 option))));
    bswap16 := K (NONE : word16 option);
    rcp32 := K (NONE : word32 option);
    rsqrt32 := K (NONE : word32 option);
    pause_rexb := NONE;
    fsin := λ_ _. NONE; fcos := λ_ _. NONE; fsincos := λ_ _. NONE;
    fptan := λ_ _. NONE; fpatan := λ_ _ _. NONE; f2xm1 := λ_ _. NONE;
    fyl2x := λ_ _ _. NONE; fyl2xp1 := λ_ _ _. NONE;
    fprem_partial := λ_ _ _. NONE; fbld_invalid := K NONE;
    x87_save_pointers := λ_ _ _ _. NONE; x87_save_selectors := λ_ _ _ _. NONE;
    mxcsr_mask := NONE;
    sha_unaligned := K (NONE : bool option)
  |>
End

(* CMP and TEST compute SUB and AND for their flags only. *)
Datatype:
  binop = ADD | OR | ADC | SBB | AND | SUB | XOR | CMP | TEST
End

Datatype:
  shift = SHL | SHR | SAR
End

(* RCL and RCR rotate through CF. *)
Datatype:
  rotate = ROL | ROR | RCL | RCR
End

(* BT copies a bit to CF; BTS, BTR and BTC also set, reset or complement it. *)
Datatype:
  bt = BT | BTS | BTR | BTC
End

(* LOOP, LOOPE and LOOPNE decrement RCX (ECX under a 32-bit address size)
   and branch while it is not 0 (and ZF is set, or clear); JRCXZ (JECXZ)
   branches when it is 0. *)
Datatype:
  loop = LOOP | LOOPE | LOOPNE | JRCXZ
End

Datatype:
  strop = MOVS | CMPS | STOS | LODS | SCAS
End

(* No repeat prefix; REP or REPE (F3, and F2 before MOVS, STOS and LODS);
   REPNE (F2 before CMPS and SCAS). *)
Datatype:
  rep = NoRep | RepE | RepNE
End

Datatype:
  flagop = CLC | STC | CMC | CLD | STD
End

Datatype:
  bitcount = TZCNT | LZCNT | POPCNT
End

(* BLSR resets, BLSI isolates and BLSMSK masks up to the lowest set bit. *)
Datatype:
  bls = BLSR | BLSI | BLSMSK
End

Datatype:
  pdep = PDEP | PEXT
End

(* Packed operations on two XMM operands. The shifts take their count from
   the low qword of the second (or from an immediate, PshiftImm); PSLLDQ
   and PSRLDQ have only the immediate form. MOVQ keeps the low qword of
   the second and clears the high one. MOVSS and MOVSD (register forms)
   replace the low dword or qword of the first; MOVHLPS and MOVLHPS move a
   qword of the second into the other half of the first; MOVDDUP,
   MOVSLDUP and MOVSHDUP duplicate the low qword or the even or odd
   dwords of the second. *)
Datatype:
  pbinop = PXOR | PADDD | PADDQ | PAND | POR | PCMPEQB | PMULLD | PMINUD | PMAXUD
         | PSUBD | PSUBQ | PABSD | PHADDD | PCMPGTQ | PMULUDQ | PMULDQ | PMINSD | PMAXSD
         | PACKUSDW | PACKSSDW | PMADDWD | PMADDUBSW | PACKUSWB | PSADBW | PAVGB | PAVGW
         | PADDUSB | PSUBUSB | PHMINPOSUW
         | PADDB | PADDW | PSUBB | PSUBW | PADDSB | PADDSW | PSUBSB | PSUBSW | PADDUSW
         | PSUBUSW | PCMPEQW | PCMPEQD | PCMPGTB | PCMPGTW | PCMPGTD | PMINUB | PMAXUB
         | PMINSW | PMAXSW | PANDN | PMULLW | PMULHW | PMULHUW | PACKSSWB
         | PUNPCKLBW | PUNPCKLWD | PUNPCKLDQ | PUNPCKLQDQ | PUNPCKHBW | PUNPCKHWD
         | PUNPCKHDQ | PUNPCKHQDQ | PSLLW | PSLLD | PSLLQ | PSRLW | PSRLD | PSRLQ | PSRAW
         | PSRAD | PSLLDQ | PSRLDQ | PSHUFB | AESIMC | PMOVSXBW | PMOVSXBD | PMOVSXDQ
         | PMOVZXBW | PMOVZXBD | PMOVZXDQ | MOVQ | MOVSS | MOVSD | MOVHLPS | MOVLHPS
         | MOVDDUP | MOVSLDUP | MOVSHDUP | PABSB | PABSW | PSIGNB | PSIGNW | PSIGND | PMULHRSW
         | PHADDW | PHADDSW | PHSUBW | PHSUBD | PHSUBSW | PCMPEQQ | PMINSB | PMAXSB | PMINUW
         | PMAXUW | PMOVSXBQ | PMOVSXWD | PMOVSXWQ | PMOVZXBQ | PMOVZXWD | PMOVZXWQ
End

(* Packed operations with two vector operands and an immediate. *)
Datatype:
  pimm = PSHUFW | PSHUFD | PSHUFLW | PSHUFHW | PALIGNR | PCLMULQDQ | AESKEYGENASSIST | SHUFPS | SHUFPD
       | BLENDPS | BLENDPD | PBLENDW | MPSADBW | INSERTPS
End

Datatype:
  gfni = GF2P8MULB | GF2P8AFFINEQB | GF2P8AFFINEINVQB
End

Datatype:
  vnni = VPDPBUSD | VPDPBUSDS | VPDPWSSD | VPDPWSSDS
End

Datatype:
  segment = FS | GS
End

Datatype:
  vl = V128 | V256
End

Datatype:
  vstr_len = VImplicit | VExplicit32 | VExplicit64
End

Datatype:
  packed_shift = Srlw | Srld | Srlq | Sraw | Srad | Sllw | Slld | Sllq | Srldq | Slldq
End

(* Mem: base (if any) + index << scale (if any) + displacement. RipRel: the
   displacement from the end of the instruction. Addr32: the address,
   truncated to 32 bits and zero-extended (a 67 address-size prefix). *)
Datatype:
  address = Mem (word4 option) (word4 option) word2 word64 | RipRel word64
          | Addr32 address | Segment segment address
End

Datatype:
  vsib_address = <| vbase : word4 option; vindex : word4; vscale : word2;
                    vdisp : word64; vaddr32 : bool; vseg : segment option |>
End

(* RmHigh r: AH, CH, DH or BH, bits 15:8 of register r (0..3), named by
   register numbers 4..7 of a byte operand without a REX prefix. *)
Datatype:
  rm = RmReg word4 | RmHigh word2 | RmMem address
End

Datatype:
  fp_format = PS | PD | SS | SD
End

Datatype:
  fp_op = FpMin | FpMax | FpCmp word8
End

Datatype:
  sd_op = AddSD | SubSD | MulSD | DivSD | SqrtSD
End

Datatype:
  fp_arith_op = FpArith sd_op | FpAddSub | FpHorizontal bool | FpDot word8 | FpRound word8
End

Datatype:
  fp_approx_op = Rcp | Rsqrt
End

Datatype:
  fp_conversion = CvtPS2PD | CvtPD2PS | CvtSS2SD | CvtSD2SS
                | CvtDQ2PS | CvtPS2DQ bool
End

Datatype:
  permil_width = PermilD | PermilQ
End

Datatype:
  broadcast_width = BroadcastB | BroadcastW | BroadcastD | BroadcastQ
End

Datatype:
  vector_shift = ShlvD | ShlvQ | ShrvD | ShrvQ | SarvD
End

Datatype:
  vtest_width = TestD | TestQ
End

Datatype:
  vmask_width = MaskD | MaskQ
End

Datatype:
  vfp_format = VPs128 | VPs256 | VPd128 | VPd256 | VSs | VSd
End

Datatype:
  vfp_minmax = VMin | VMax
End

Datatype:
  vfp_horizontal = VAddSub | VHadd | VHsub
End

Datatype:
  vfp_dot_format = VDotPs128 | VDotPs256 | VDotPd128
End

Datatype:
  vfp_approx_format = VApproxPs128 | VApproxPs256 | VApproxSs
End

Datatype:
  vfp_packed_conversion = VCvtPS2PD | VCvtPD2PS | VCvtDQ2PS | VCvtDQ2PD
                        | VCvtPS2DQ | VCvtTPS2DQ | VCvtPD2DQ | VCvtTPD2DQ
End

Datatype:
  fma_order = Fma132 | Fma213 | Fma231
End

Datatype:
  fma_op = FmaAdd | FmaSub | FmaNegAdd | FmaNegSub | FmaAddSub | FmaSubAdd
End

Datatype:
  fma_scalar_op = FmaScalarAdd | FmaScalarSub | FmaScalarNegAdd | FmaScalarNegSub
End

Datatype:
  gather_shape = GatherDD128 | GatherDQ128 | GatherQD128 | GatherQQ128
               | GatherDD256 | GatherDQ256 | GatherQD256 | GatherQQ256
End

(* Instructions take the destination first. A size is the operand size:
   S8 for byte forms, S16 with a 66 prefix, S64 with REX.W, S32 otherwise
   (S64 by default for stack and branch operands). Immediates are held
   sign-extended to 64 bits. The bool of Loop, Xlat and StringOp is a 32-bit
   address size (a 67 prefix): ECX, EBX, ESI and EDI in place of RCX, RBX,
   RSI and RDI. *)
Datatype:
  x87_store = X87Copy | X87CopyPop | X87CopyPopNoCheck
End

Datatype:
  x87_arith_form = X87ToTop | X87ToStack | X87ToStackPop
End

Datatype:
  x87_control = X87IncTop | X87DecTop | X87Init | X87Clear | X87Wait
              | X87Nop | X87EnableInterrupts | X87DisableInterrupts | X87SetProtectedMode
End

Datatype:
  x87_constant = X87One | X87L2T | X87L2E | X87Pi | X87Lg2 | X87Ln2 | X87Zero
End

Datatype:
  x87_int_store = X87IntStore | X87IntPop | X87IntTruncate
End

Datatype:
  simd_ext =
    Sha sha_op word4 rm word8
  | Gfni gfni word4 rm word8
  | VGfni vl gfni word4 word4 rm word8
  | Vnni vl vnni word4 word4 rm
  | VAesRound vl aes_round word4 word4 rm
End

Datatype:
  x87_mmx_instr =
    X87Arith f80_binop x87_arith_form word3
  | X87ArithMem f80_binop bool address
  | X87Sqrt
  | X87ArithInt f80_binop size address
  | X87Compare bool bool num word3
  | X87CompareMem bool bool address
  | X87CompareInt size bool address
  | X87Cmov word4 word3
  | X87Test | X87Examine
  | X87Sign bool
  | X87LoadFloat bool address
  | X87StoreFloat bool bool address
  | X87LoadInt size address
  | X87StoreInt x87_int_store size address
  | X87LoadConst x87_constant
  | X87Round | X87Scale | X87Extract | X87Remainder bool
  | X87Trans x87_trans
  | X87LoadBCD address | X87StoreBCD address
  | X87RestoreEnv bool bool address | X87SaveEnv bool bool address
  | FxSave bool address | FxRestore bool address
  | X87Load80 address
  | X87LoadStack word3
  | X87Store80 address
  | X87StoreStack x87_store word3
  | X87Exchange word3
  | X87Free bool word3
  | X87Control x87_control
  | X87LoadCW address
  | X87StoreCW address
  | X87StoreSW rm
  | MmxLoad size word3 rm
  | MmxStore size rm word3
  | MmxLoadQ word3 rm
  | MmxStoreQ rm word3
  | MmxPacked pbinop word3 rm
  | MmxPackedImm pimm word3 rm word8
  | MmxShift pbinop word3 word8
  | MmxInsert word3 rm word8
  | MmxExtract word4 word3 word8
  | MmxMovmsk word4 word3
  | MmxMaskmov bool (segment option) word3 word3
  | Movdq2q word3 word4
  | Movq2dq word4 word3
  | CvtPi2Xmm bool word4 rm
  | CvtXmm2Pi bool bool word3 rm
  | Emms
End

Datatype:
  sse_instr =
    Ldmxcsr address
  | Stmxcsr address
  | FpBinary fp_format fp_op word4 rm
  | Comis bool bool word4 rm
  | ScalarSD sd_op word4 rm
  | FpArithmetic fp_format fp_arith_op word4 rm
  | FpApprox fp_approx_op bool word4 rm  (* 0F 52/53 /r: packed, F3: scalar *)
  | FpConvert fp_conversion word4 rm
  | CvtSI2SS size word4 rm
  | CvtSS2SI bool size word4 rm
  | CvtSI2SD size word4 rm
  | CvtSD2SI bool size word4 rm
  | CvtPD2DQ bool word4 rm
  | CvtDQ2PD word4 rm
  | VecLoad bool word4 address          (* (66) 0F 10, F3 0F 6F /r: MOVUPS, MOVUPD, MOVDQU
                                           xmm, m128; F2 0F F0 /r: LDDQU; (66) 0F 28,
                                           66 0F 6F, 66 0F 38 2A /r: MOVAPS, MOVAPD, MOVDQA,
                                           MOVNTDQA (aligned, T) *)
  | VecStore bool address word4         (* (66) 0F 11, F3 0F 7F /r: MOVUPS, MOVUPD, MOVDQU
                                           m128, xmm; (66) 0F 29, 2B, 66 0F 7F, E7 /r:
                                           MOVAPS, MOVAPD, MOVNTPS, MOVNTPD, MOVDQA, MOVNTDQ
                                           (aligned, T) *)
  | VecMov word4 word4                  (* (66) 0F 10, 28, 66, F3 0F 6F /r: MOVUPS, MOVUPD,
                                           MOVAPS, MOVAPD, MOVDQA, MOVDQU xmm, xmm (and
                                           (66) 0F 11, 29, 66, F3 0F 7F /r, destination in
                                           r/m) *)
  | Pbinop pbinop word4 rm              (* the forms of pbinop_opcode: op xmm, xmm/mem, the
                                           memory operand pbinop_bytes long; F3, F2 0F 10, 11
                                           /r: MOVSS, MOVSD xmm, xmm; 0F 12, 16 /r: MOVHLPS,
                                           MOVLHPS xmm, xmm *)
  | PbinopImm pimm word4 rm word8       (* 66 0F 70, F2 0F 70, F3 0F 70 /r ib: PSHUFD, PSHUFLW,
                                           PSHUFHW; (66) 0F C6 /r ib: SHUFPS, SHUFPD;
                                           the forms of pimm_0f3a: op xmm, xmm/m128, imm8
                                           (INSERTPS: xmm/m32) *)
  | PshiftImm pbinop word4 word8        (* 66 0F 71, 72, 73 /2 /3 /4 /6 /7 ib: shifts of
                                           an xmm by imm8 *)
  | Pblendvb size word4 rm              (* 66 0F 38 10, 14, 15 /r: PBLENDVB (S8), BLENDVPS (S32),
                                           BLENDVPD (S64) xmm, xmm/m128, XMM0: the lanes
                                           whose XMM0 lane has its sign bit set come from
                                           the source *)
  | Ptest word4 rm                      (* 66 0F 38 17 /r: PTEST xmm, xmm/m128 *)
  | Pcmpstr (size option) bool word4 rm word8
                                        (* 66 0F 3A 60, 61 /r ib: PCMPESTRM, PCMPESTRI xmm,
                                           xmm/m128, imm8, lengths in EAX and EDX (S32) or
                                           with REX.W RAX and RDX (S64); 66 0F 3A 62, 63 /r
                                           ib: PCMPISTRM, PCMPISTRI (NONE: up to the first
                                           null element); the index forms (T) write ECX,
                                           the mask forms XMM0 *)
  | AesRound aes_round word4 rm         (* 66 0F 38 DC..DF /r: AES round, xmm or aligned m128 *)
  | Pinsr size word4 rm word8           (* 66 0F C4 /r ib: PINSRW xmm, r32/m16, imm8 (S16);
                                           66 0F 3A 20 /r ib: PINSRB xmm, r32/m8, imm8 (S8);
                                           66 0F 3A 22 /r ib: PINSRD (S32), with REX.W
                                           PINSRQ (S64) xmm, r/m, imm8; (66) 0F 12, 16 /r:
                                           MOVLPS, MOVLPD, MOVHPS, MOVHPD xmm, m64 (S64,
                                           lane 0 or 1) *)
  | Pextr size rm word4 word8           (* 66 0F C5 /r ib: PEXTRW r32, xmm, imm8 (S16);
                                           66 0F 3A 14, 15, 17 /r ib: PEXTRB (S8), PEXTRW
                                           (S16), EXTRACTPS (S32) r/m, xmm, imm8;
                                           66 0F 3A 16 /r ib: PEXTRD (S32), with REX.W
                                           PEXTRQ (S64) r/m, xmm, imm8; 66 0F 7E /r: MOVD,
                                           with REX.W MOVQ r/m, xmm (lane 0); 66 0F D6 /r:
                                           MOVQ m64, xmm (S64, lane 0); F3, F2 0F 11 /r:
                                           MOVSS m32, MOVSD m64, xmm (lane 0); (66) 0F 13,
                                           17 /r: MOVLPS, MOVLPD, MOVHPS, MOVHPD m64, xmm
                                           (S64, lane 0 or 1) *)
  | MovdXmm size word4 rm               (* 66 0F 6E /r: MOVD xmm, r/m32 (S32); with REX.W
                                           MOVQ xmm, r/m64 (S64); F3, F2 0F 10 /r: MOVSS
                                           xmm, m32, MOVSD xmm, m64 *)
  | Movmsk size word4 word4             (* 66 0F D7 /r: PMOVMSKB r32, xmm (S8); (66) 0F 50 /r:
                                           MOVMSKPS (S32), MOVMSKPD (S64): the sign bits of
                                           the lanes *)
  | Maskmov bool (segment option) word4 word4  (* 66 0F F7 /r: MASKMOVDQU xmm, xmm to [RDI] ([EDI]
                                           with a 32-bit address size, T) *)
End

Datatype:
  avx_instr =
    VPbinop vl pbinop word4 word4 rm
  | VPbinopImm vl pimm word4 word4 rm word8
  | VPshiftImm vl packed_shift word4 word4 word8
  | VBlendv vl size word4 word4 rm word4
  | VPtest vl word4 rm
  | VMovmsk size word4 word4
  | VMaskmovdqu address word4 word4
  | VVecLoad vl bool word4 address
  | VVecStore vl bool address word4
  | VVecMov vl word4 word4
  | VMovdXmm size word4 rm
  | VPinsr size word4 word4 rm word8
  | VPcmpstr vstr_len bool word4 rm word8
  | VPerm2 word4 word4 rm word8
  | VPerm32 word4 word4 rm
  | VPerm64 word4 rm word8
  | VPermil vl permil_width word4 word4 rm
  | VPermilImm vl permil_width word4 rm word8
  | VBroadcast vl broadcast_width word4 rm
  | VBroadcast128 word4 address
  | VInsert128 word4 word4 rm word8
  | VExtract128 rm word4 word8
  | VShiftVar vl vector_shift word4 word4 rm
  | VPblendd vl word4 word4 rm word8
  | VTest vl vtest_width word4 rm
  | VMaskLoad vl vmask_width word4 word4 address
  | VMaskStore vl vmask_width address word4 word4
  | VFpArith vfp_format sd_op word4 word4 rm
  | VFpMinMax vfp_format vfp_minmax word4 word4 rm
  | VFpCmp vfp_format word4 word4 rm word8
  | VFpRound vfp_format word4 word4 rm word8
  | VFpHorizontal vl bool vfp_horizontal word4 word4 rm
  | VFpDot vfp_dot_format word4 word4 rm word8
  | VFpApprox vfp_approx_format fp_approx_op word4 word4 rm
  | VCvtPH2PS vl word4 rm
  | VCvtPS2PH vl word4 rm word8
  | VFpConvert vl vfp_packed_conversion word4 rm
  | VFpConvertScalar bool word4 word4 rm    (* T: from single to double *)
  | VFmaPacked vl bool fma_op fma_order word4 word4 rm
  | VFmaScalar bool fma_scalar_op fma_order word4 word4 rm
  | VCvtSI2Fp bool bool word4 word4 rm     (* double precision, 64-bit integer *)
  | VCvtFp2SI bool bool bool word4 rm      (* double precision, 64-bit integer, truncate *)
  | VGather gather_shape word4 vsib_address word4
  | Vzeroupper
  | Vzeroall
End

Datatype:
  evex_width = Evex128 | Evex256 | Evex512
End

Datatype:
  evex_mask = EvexUnmasked | EvexMerge word3 | EvexZero word3
End

Datatype:
  evex_source = EvexReg word5 | EvexMem address | EvexBroadcast address
End

Datatype:
  k_binary = KAnd | KAndN | KOr | KXnor | KXor | KAdd | KUnpack
End

Datatype:
  avx512_instr =
    EvexAddI evex_width bool evex_mask word5 word5 evex_source
  | EvexAddF evex_width bool evex_mask word5 word5 evex_source
  | EvexAddER bool evex_mask word5 word5 word5 word2
  | EvexMove evex_width bool evex_mask word5 evex_source
  | EvexStore evex_width bool evex_mask address word5
  | KMove size word3 word3
  | KLoad size word3 rm
  | KStore size rm word3
  | KBinary k_binary size word3 word3 word3
  | KNot size word3 word3
  | KShift bool size word3 word3 word8
  | KTest bool size word3 word3
End

Datatype:
  x86_instr =
    MovImm size rm word64               (* B0+r ib, B8+r iw/id/io, C6 /0 ib, C7 /0 iz *)
  | Mov size rm rm                      (* 88..8B /r; A0..A3 moffs64 *)
  | Binop binop size rm rm              (* 00..3B /r: ADD .. CMP; 84, 85 /r: TEST *)
  | BinopImm binop size rm word64       (* 04..3D: AL/rAX, imm; 80, 81, 83 /digit;
                                           A8, A9; F6, F7 /0: TEST *)
  | Movx bool size size word4 rm        (* 0F B6, B7, BE, BF /r: MOVZX, MOVSX (signed);
                                           63 /r: MOVSXD: destination and source sizes *)
  | Cbw size                            (* 98: CBW, CWDE, CDQE *)
  | Cwd size                            (* 99: CWD, CDQ, CQO *)
  | Lea size word4 address              (* 8D /r *)
  | Not size rm                         (* F6, F7 /2 *)
  | Neg size rm                         (* F6, F7 /3 *)
  | Inc size rm                         (* FE, FF /0 *)
  | Dec size rm                         (* FE, FF /1 *)
  | Shift shift size rm (word8 option)  (* C0, C1 /4 /5 /7 ib; D0, D1 (SOME 1w);
                                           D2, D3 (by CL: NONE) *)
  | Rotate rotate size rm (word8 option) (* C0, C1, D0..D3 /0..3 *)
  | Imul size word4 rm (word64 option)  (* 0F AF /r; 69 /r iz, 6B /r ib (SOME imm) *)
  | MulWide bool size rm                (* F6, F7 /4 /5: MUL, IMUL (signed) into rDX:rAX *)
  | Div bool size rm                    (* F6, F7 /6 /7: DIV, IDIV (signed) *)
  | ShiftDouble bool size rm word4 (word8 option)
                                        (* 0F A4 ib, A5 (CL): SHLD (T); 0F AC, AD: SHRD *)
  | Bswap size word4                    (* 0F C8+r *)
  | Xchg size rm rm                     (* 86, 87 /r; 90+r *)
  | PauseRexB size                       (* F3 REX.B 90 *)
  | Xadd size rm rm                     (* 0F C0, C1 /r *)
  | Cmpxchg size rm rm                  (* 0F B0, B1 /r *)
  | Cmpxchg2 bool address               (* 0F C7 /1: CMPXCHG8B; REX.W: CMPXCHG16B (T) *)
  | Bt bt size rm word4                 (* 0F A3, AB, B3, BB /r: bit offset in a register *)
  | BtImm bt size rm word8              (* 0F BA /4..7 ib *)
  | BitScan bool size word4 rm          (* 0F BC, BD /r: BSF, BSR (reverse) *)
  | BitCount bitcount size word4 rm     (* F3 0F BC, BD, B8 /r: TZCNT, LZCNT, POPCNT *)
  | Adx bool size word4 rm              (* 66, F3 0F 38 F6 /r: ADCX, ADOX (T) *)
  | Movbe size rm rm                    (* 0F 38 F0, F1 /r, one operand in memory *)
  | Crc32 size word4 rm                 (* F2 0F 38 F0, F1 /r: the source size *)
  | Cmov word4 size word4 rm            (* 0F 40..4F /r *)
  | Setcc word4 rm                      (* 0F 90..9F /r *)
  | Mulx size word4 word4 rm            (* VEX.LZ.F2.0F38 F6 /r: high, low, source *)
  | Rorx size word4 rm word8            (* VEX.LZ.F2.0F3A F0 /r ib *)
  | ShiftX shift size word4 rm word4    (* VEX.LZ.66, F3, F2.0F38 F7 /r: SHLX, SARX, SHRX
                                           (count in vvvv) *)
  | Andn size word4 word4 rm            (* VEX.LZ.0F38 F2 /r: d, inverted vvvv, r/m *)
  | Bzhi size word4 rm word4            (* VEX.LZ.0F38 F5 /r: index in vvvv *)
  | Bls bls size word4 rm               (* VEX.LZ.0F38 F3 /1 /3 /2: destination in vvvv *)
  | Pdep pdep size word4 word4 rm       (* VEX.LZ.F2, F3.0F38 F5 /r: PDEP, PEXT d, vvvv, mask *)
  | Bextr size word4 rm word4           (* VEX.LZ.0F38 F7 /r: control in vvvv *)
  | Push size rm                        (* 50+r; FF /6 *)
  | PushImm size word64                 (* 6A ib, 68 iz *)
  | Pop size rm                         (* 58+r; 8F /0 *)
  | Pushf size                          (* 9C *)
  | Popf size                           (* 9D *)
  | Lahf                                (* 9F *)
  | Sahf                                (* 9E *)
  | FlagOp flagop                       (* F8, F9, F5, FC, FD *)
  | Leave size                          (* C9 *)
  | Enter size word16 word8             (* C8 iw ib *)
  | Call word64                         (* E8 cd *)
  | CallInd rm                          (* FF /2 *)
  | Jcc word4 word64                    (* 70..7F cb; 0F 80..8F cd *)
  | Jmp word64                          (* EB cb; E9 cd *)
  | JmpInd rm                           (* FF /4 *)
  | Loop bool loop word64               (* E0..E3 cb; 67 E3: JECXZ *)
  | Ret word16                          (* C3; C2 iw *)
  | Xlat bool (segment option)          (* D7 *)
  | StringOp strop size rep bool (segment option)  (* A4..A7, AA..AF *)
  | Nop                                 (* 90, F3 90, the hint NOPs 0F 0D, 0F 18..1F /r and
                                           the prefetches 0F 18 /0..3 *)
  | ReadSegBase segment bool word4      (* F3 0F AE /0,/1, REX.W selects 64 bits *)
  | WriteSegBase segment bool word4     (* F3 0F AE /2,/3, REX.W selects 64 bits *)
  | SimdExt simd_ext
  | X87Instr x87_mmx_instr
  | SseInstr sse_instr
  | AvxInstr avx_instr
  | Avx512Instr avx512_instr
End

(* Divide: the divide error (#DE) of DIV and IDIV. Alignment: the general
   protection fault (#GP) on an unaligned SIMD operand that requires
   alignment or a non-canonical FS/GS base written by WRFSBASE/WRGSBASE. *)
Datatype:
  fault_kind = Unsupported | Fetch | Load | Store | Divide | Alignment
End

Datatype:
  x86_result = Next 's | Fault fault_kind
End

(* Decoding *)

Definition reg_num_def:
  reg_num high (field:word3) : word4 = (if high then 8w else 0w) + w2w field
End

Definition le_word_def:
  le_word [] = 0w : word64 ∧
  le_word (b::bs) = w2w (b:word8) || (le_word bs << 8)
End

(* A decoder's outcome on a byte list: the value and the number of bytes it
   takes; Truncated when the list ends before the decoder has the bytes it
   needs; Rejected when the bytes it has are no modelled form. *)
Datatype:
  decoded = Decoded 'a num | Truncated | Rejected
End

(* An operand outside the forms an opcode allows. *)
Definition unmatched_def:
  unmatched (Decoded v n) = Rejected ∧
  unmatched Truncated = Truncated ∧
  unmatched Rejected = Rejected
End

(* The displacement of a ModRM memory operand of the given mod. *)
Definition displacement_def:
  displacement (md:word2) bytes =
    if md = 0w then Decoded (0w : word64) 0
    else if md = 1w then
      (case bytes of [] => Truncated | b::_ => Decoded (sw2sw (b:word8)) 1)
    else if LENGTH bytes < 4 then Truncated
    else Decoded (sw2sw (w2w (le_word (TAKE 4 bytes)) : word32)) 4
End

Definition memory_address_def:
  memory_address a32 seg a =
    let off = if a32 then Addr32 a else a in
      case seg of NONE => off | SOME sr => Segment sr off
End

(* ModRM (and SIB) bytes under the REX bits r, x, b, address size and
   segment override: the reg field and the r/m operand. *)
Definition decode_modrm_def:
  decode_modrm (r,x,b,a32,seg) [] = Truncated ∧
  decode_modrm (r,x,b,a32,seg) (modrm::rest) =
    let md = (7 >< 6) modrm : word2;
        reg = reg_num r ((5 >< 3) modrm);
        field = (2 >< 0) modrm : word3
    in
      if md = 3w then Decoded (reg, RmReg (reg_num b field)) 1
      else if field = 4w then
        (case rest of
           [] => Truncated
         | sib::rest' =>
             let base = (2 >< 0) sib : word3;
                 index = reg_num x ((5 >< 3) sib);
                 scale = (7 >< 6) sib : word2;
                 idx = if index = 4w then NONE else SOME index
             in
               if base = 5w ∧ md = 0w then
                 (case displacement 2w rest' of
                    Decoded d n => Decoded (reg, RmMem (memory_address a32 seg (Mem NONE idx scale d))) (2 + n)
                  | other => unmatched other)
               else
                 case displacement md rest' of
                   Decoded d n =>
                     Decoded (reg, RmMem (memory_address a32 seg (Mem (SOME (reg_num b base)) idx scale d)))
                             (2 + n)
                 | other => unmatched other)
      else if field = 5w ∧ md = 0w then
        (case displacement 2w rest of
           Decoded d n => Decoded (reg, RmMem (memory_address a32 seg (RipRel d))) (1 + n)
         | other => unmatched other)
      else
        case displacement md rest of
          Decoded d n =>
            Decoded (reg, RmMem (memory_address a32 seg (Mem (SOME (reg_num b field)) NONE 0w d))) (1 + n)
        | other => unmatched other
End

(* Prefixes in 64-bit mode: 66 (operand size, or a vector form's mandatory
   prefix), 67 (32-bit address size), F2 and F3 (repeat, or mandatory
   prefixes), LOCK (F0), the null segment overrides 2E, 3E, 26 and 36, which are
   ignored, FS and GS overrides (64 and 65), and REX bytes (40-4F), which
   count only right before the opcode. *)
Definition split_prefixes_def:
  split_prefixes [] = ([], []) ∧
  split_prefixes (b::bs) =
    if b = 0x66w ∨ b = 0x67w ∨ b = 0xF2w ∨ b = 0xF3w ∨ b = 0x2Ew ∨ b = 0x3Ew ∨ b = 0x26w ∨
       b = 0x36w ∨ b = 0x64w ∨ b = 0x65w ∨ b = 0xF0w ∨ b && 0xF0w = 0x40w then
      (let (ps, rest) = split_prefixes bs in (b::ps, rest))
    else ([], b::bs)
End

Definition has_prefix_def:
  has_prefix (p:word8) [] = F ∧
  has_prefix p (b::bs) = (b = p ∨ has_prefix p bs)
End

Definition has_rex_def:
  has_rex [] = F ∧
  has_rex (b::bs) = (b && 0xF0w = 0x40w ∨ has_rex bs)
End

(* The last FS/GS override wins. Null overrides do not replace it. *)
Definition last_segment_def:
  last_segment [] = NONE ∧
  last_segment (b::bs) =
    if b = 0x64w then SOME FS else if b = 0x65w then SOME GS else last_segment bs
End

(* What the prefixes say: an operand-size (66) prefix, an address-size (67)
   prefix, the repeat prefix (F2 or F3, 0w when absent) and the REX byte (0w
   when absent). *)
Datatype:
  prefix = <| opsize : bool; addr32 : bool; rep : word8; rex : word8; seg : segment option |>
End

(* The operand size of a form with byte (S8) and full-size variants, at its
   full size. *)
Definition op_size_def:
  op_size pf = if word_bit 3 pf.rex then S64 else if pf.opsize then S16 else S32
End

(* The operand size of a stack form, 64 bits unless a 66 prefix makes it 16. *)
Definition stack_size_def:
  stack_size pf = if pf.opsize ∧ ¬word_bit 3 pf.rex then S16 else S64
End

(* The REX bits R, X and B, address size and segment for decode_modrm. *)
Definition modrm_bits_def:
  modrm_bits pf = (word_bit 2 pf.rex, word_bit 1 pf.rex, word_bit 0 pf.rex, pf.addr32, pf.seg)
End

(* An operand of size sz: registers 4..7 of a byte operand are AH..BH
   without a REX prefix. *)
Definition sized_def:
  sized sz (rex:word8) (RmReg r) =
    (if sz = S8 ∧ rex = 0w ∧ 4w ≤₊ r then RmHigh (w2w (r - 4w)) else RmReg r) ∧
  sized sz rex (RmHigh h) = RmHigh h ∧
  sized sz rex (RmMem a) = RmMem a
End

(* A k-byte little-endian immediate, sign-extended (k = 1, 2 or 4) or whole
   (k = 8). *)
Definition imm_value_def:
  imm_value k (v:word64) =
    if k = 1 then sw2sw (w2w v : word8) : word64
    else if k = 2 then sw2sw (w2w v : word16)
    else if k = 4 then sw2sw (w2w v : word32)
    else v
End

Definition immediate_def:
  immediate k bytes =
    if LENGTH bytes < k then Truncated
    else Decoded (imm_value k (le_word (TAKE k bytes))) k
End

(* The bytes of the immediate of a size-sz form. *)
Definition imm_bytes_def:
  imm_bytes S8 = 1n ∧ imm_bytes S16 = 2 ∧ imm_bytes S32 = 4 ∧ imm_bytes S64 = 4
End

(* A ModRM operand followed by a k-byte immediate (none for k = 0). *)
Definition modrm_imm_def:
  modrm_imm bits k bytes =
    case decode_modrm bits bytes of
      Decoded (reg, rm) n =>
        (case immediate k (DROP n bytes) of
           Decoded v m => Decoded (reg, rm, v) (n + m)
         | other => unmatched other)
    | other => unmatched other
End

(* The ModRM reg field of an opcode group, before the ModRM byte is decoded. *)
Definition reg_field_def:
  reg_field [] = NONE ∧
  reg_field (m::rest) = SOME ((5 >< 3) m : word3)
End

Definition alu_def:
  alu (d:word3) =
    if d = 0w then ADD else if d = 1w then OR else if d = 2w then ADC
    else if d = 3w then SBB else if d = 4w then AND else if d = 5w then SUB
    else if d = 6w then XOR else CMP
End

Definition rotate_op_def:
  rotate_op (d:word3) = if d = 0w then ROL else if d = 1w then ROR else if d = 2w then RCL else RCR
End

Definition bt_op_def:
  bt_op (d:word2) = if d = 0w then BT else if d = 1w then BTS else if d = 2w then BTR else BTC
End

(* A4..A7 and AA..AF; F3 repeats, as does F2 but before CMPS and SCAS,
   where it is REPNE. *)
Definition string_op_def:
  string_op (op:word8) =
    if op <₊ 0xA6w then MOVS else if op <₊ 0xA8w then CMPS else if op <₊ 0xACw then STOS
    else if op <₊ 0xAEw then LODS else SCAS
End

Definition string_rep_def:
  string_rep (op:word8) (rep:word8) =
    if rep = 0w then NoRep
    else if rep = 0xF2w ∧ (string_op op = CMPS ∨ string_op op = SCAS) then RepNE
    else RepE
End

(* A ModRM operand that must be a register: other operands are rejected
   from the ModRM byte, before any SIB or displacement byte. *)
Definition decode_reg_modrm_def:
  decode_reg_modrm bits [] = Truncated ∧
  decode_reg_modrm bits (modrm::rest) =
    if (7 >< 6) modrm = (3w:word2) then decode_modrm bits (modrm::rest) else Rejected
End

(* The op xmm, xmm/mem forms 0F b after the mandatory prefix p (66, F2, F3,
   or 0w for none). The PS and PD forms of the bitwise ops and unpacks are
   the integer ops on the same bits. *)
Definition pbinop_opcode_def:
  pbinop_opcode (p:word8) (b:word8) : pbinop option =
    if p = 0x66w then
      ALOOKUP [(0x60w, PUNPCKLBW); (0x61w, PUNPCKLWD); (0x62w, PUNPCKLDQ); (0x63w, PACKSSWB);
               (0x64w, PCMPGTB); (0x65w, PCMPGTW); (0x66w, PCMPGTD); (0x67w, PACKUSWB);
               (0x68w, PUNPCKHBW); (0x69w, PUNPCKHWD); (0x6Aw, PUNPCKHDQ); (0x6Bw, PACKSSDW);
               (0x6Cw, PUNPCKLQDQ); (0x6Dw, PUNPCKHQDQ); (0x74w, PCMPEQB); (0x75w, PCMPEQW);
               (0x76w, PCMPEQD); (0xD1w, PSRLW); (0xD2w, PSRLD); (0xD3w, PSRLQ);
               (0xD4w, PADDQ); (0xD5w, PMULLW); (0xD8w, PSUBUSB); (0xD9w, PSUBUSW);
               (0xDAw, PMINUB); (0xDBw, PAND); (0xDCw, PADDUSB); (0xDDw, PADDUSW);
               (0xDEw, PMAXUB); (0xDFw, PANDN); (0xE0w, PAVGB); (0xE1w, PSRAW); (0xE2w, PSRAD);
               (0xE3w, PAVGW); (0xE4w, PMULHUW); (0xE5w, PMULHW); (0xE8w, PSUBSB);
               (0xE9w, PSUBSW); (0xEAw, PMINSW); (0xEBw, POR); (0xECw, PADDSB); (0xEDw, PADDSW);
               (0xEEw, PMAXSW); (0xEFw, PXOR); (0xF1w, PSLLW); (0xF2w, PSLLD); (0xF3w, PSLLQ);
               (0xF4w, PMULUDQ); (0xF5w, PMADDWD); (0xF6w, PSADBW); (0xF8w, PSUBB);
               (0xF9w, PSUBW); (0xFAw, PSUBD); (0xFBw, PSUBQ); (0xFCw, PADDB); (0xFDw, PADDW);
               (0xFEw, PADDD); (0x14w, PUNPCKLQDQ); (0x15w, PUNPCKHQDQ); (0x54w, PAND);
               (0x55w, PANDN); (0x56w, POR); (0x57w, PXOR)] b
    else if p = 0xF3w then ALOOKUP [(0x7Ew, MOVQ); (0x12w, MOVSLDUP); (0x16w, MOVSHDUP)] b
    else if p = 0xF2w then (if b = 0x12w then SOME MOVDDUP else NONE)
    else ALOOKUP [(0x14w, PUNPCKLDQ); (0x15w, PUNPCKHDQ); (0x54w, PAND); (0x55w, PANDN);
                  (0x56w, POR); (0x57w, PXOR)] b
End

(* The op xmm, xmm/mem forms 66 0F 38 b. *)
Definition pbinop_0f38_def:
  pbinop_0f38 (b:word8) : pbinop option =
    ALOOKUP [(0x00w, PSHUFB); (0x02w, PHADDD); (0x04w, PMADDUBSW); (0x1Ew, PABSD);
             (0x20w, PMOVSXBW); (0x21w, PMOVSXBD); (0x25w, PMOVSXDQ); (0x28w, PMULDQ);
             (0x2Bw, PACKUSDW); (0x30w, PMOVZXBW); (0x31w, PMOVZXBD); (0x35w, PMOVZXDQ);
             (0x37w, PCMPGTQ); (0x39w, PMINSD); (0x3Bw, PMINUD); (0x3Dw, PMAXSD);
             (0x3Fw, PMAXUD); (0x40w, PMULLD); (0x41w, PHMINPOSUW); (0xDBw, AESIMC);
             (0x01w, PHADDW); (0x03w, PHADDSW); (0x05w, PHSUBW); (0x06w, PHSUBD);
             (0x07w, PHSUBSW); (0x08w, PSIGNB); (0x09w, PSIGNW); (0x0Aw, PSIGND);
             (0x0Bw, PMULHRSW); (0x1Cw, PABSB); (0x1Dw, PABSW); (0x22w, PMOVSXBQ);
             (0x23w, PMOVSXWD); (0x24w, PMOVSXWQ); (0x29w, PCMPEQQ); (0x32w, PMOVZXBQ);
             (0x33w, PMOVZXWD); (0x34w, PMOVZXWQ); (0x38w, PMINSB); (0x3Aw, PMINUW);
             (0x3Cw, PMAXSB); (0x3Ew, PMAXUW)] b
End

(* The op xmm, xmm/mem, imm8 forms 66 0F 3A b. *)
Definition pimm_0f3a_def:
  pimm_0f3a (b:word8) : pimm option =
    ALOOKUP [(0x0Cw, BLENDPS); (0x0Dw, BLENDPD); (0x0Ew, PBLENDW); (0x0Fw, PALIGNR);
             (0x21w, INSERTPS); (0x42w, MPSADBW); (0x44w, PCLMULQDQ); (0xDFw, AESKEYGENASSIST)] b
End

Definition pshuf_opcode_def:
  pshuf_opcode (p:word8) =
    if p = 0x66w then PSHUFD else if p = 0xF2w then PSHUFLW else PSHUFHW
End

(* The shift of 66 0F 71, 72 or 73 /d ib. *)
Definition pshift_digit_def:
  pshift_digit (b:word8) (d:word3) : packed_shift option =
    if d = 2w then SOME (if b = 0x71w then Srlw else if b = 0x72w then Srld else Srlq)
    else if d = 4w ∧ b ≠ 0x73w then SOME (if b = 0x71w then Sraw else Srad)
    else if d = 6w then SOME (if b = 0x71w then Sllw else if b = 0x72w then Slld else Sllq)
    else if b = 0x73w ∧ d = 3w then SOME Srldq
    else if b = 0x73w ∧ d = 7w then SOME Slldq
    else NONE
End

Definition packed_shift_op_def:
  packed_shift_op Srlw = PSRLW ∧ packed_shift_op Srld = PSRLD ∧ packed_shift_op Srlq = PSRLQ ∧
  packed_shift_op Sraw = PSRAW ∧ packed_shift_op Srad = PSRAD ∧
  packed_shift_op Sllw = PSLLW ∧ packed_shift_op Slld = PSLLD ∧ packed_shift_op Sllq = PSLLQ ∧
  packed_shift_op Srldq = PSRLDQ ∧ packed_shift_op Slldq = PSLLDQ
End

Definition aes_opcode_def:
  aes_opcode (b:word8) =
    if b = 0xDCw then SOME AESENC else
    if b = 0xDDw then SOME AESENCLAST else
    if b = 0xDEw then SOME AESDEC else
    if b = 0xDFw then SOME AESDECLAST else NONE
End

(* Direction, alignment, and whether ModRM must name memory. *)
Definition vec_move_opcode_def:
  vec_move_opcode (p:word8) (op:word8) =
    let ps = (p = 0w ∨ p = 0x66w); dq = (p = 0x66w ∨ p = 0xF3w) in
      if ps ∧ (op = 0x10w ∨ op = 0x28w) ∨ dq ∧ op = 0x6Fw ∨ p = 0xF2w ∧ op = 0xF0w then
        SOME (F, op = 0x28w ∨ p = 0x66w ∧ op = 0x6Fw, op = 0xF0w)
      else if ps ∧ (op = 0x11w ∨ op = 0x29w ∨ op = 0x2Bw) ∨ dq ∧ op = 0x7Fw ∨
              p = 0x66w ∧ op = 0xE7w then
        SOME (T, op ≠ 0x11w ∧ p ≠ 0xF3w, op = 0x2Bw ∨ op = 0xE7w)
      else NONE
End

Definition decode_vec_move_def:
  decode_vec_move load_inst store_inst copy_inst bits save aligned mem_only rest =
    case decode_modrm bits rest of
      Decoded (x, RmMem a) n => Decoded (if save then store_inst aligned a x else load_inst aligned x a) n
    | Decoded (x, RmReg y) n =>
        if mem_only then Rejected else Decoded (if save then copy_inst y x else copy_inst x y) n
    | other => unmatched other
End

Definition lane_move_opcode_def:
  lane_move_opcode sz (op:word8) =
    ALOOKUP [(0x14w, S8); (0x15w, S16); (0x16w, sz); (0x17w, S32);
             (0x20w, S8); (0x22w, sz)] op
End

(* The vector forms 0F b after the mandatory prefix p (0w when absent), the
   REX byte and the address size, with the bytes from b on and the number
   of bytes from the 0F on. REX.R and REX.B select XMM8..XMM15 and
   R8..R15; REX.W selects the 64-bit general-purpose operand of MOVD,
   PINSRD and PEXTRD (MOVQ, PINSRQ, PEXTRQ), MOVNTI, and scalar floating-
   point conversions to and from integers, and is ignored by
   the other forms. *)
Definition fp_arith_opcode_def:
  fp_arith_opcode op =
    ALOOKUP [(0x58w, AddSD); (0x5Cw, SubSD); (0x59w, MulSD);
             (0x5Ew, DivSD); (0x51w, SqrtSD)] (op:word8)
End

Definition mmx_packed_opcode_def:
  mmx_packed_opcode (op:word8) =
    if 0x60w ≤₊ op ∧ op ≤₊ 0x6Bw ∨ 0x74w ≤₊ op ∧ op ≤₊ 0x76w ∨ 0xD1w ≤₊ op then
      pbinop_opcode 0x66w op
    else NONE
End

Definition mmx_operand_def:
  mmx_operand (RmReg r) = RmReg (r && 7w) ∧
  mmx_operand (RmHigh r) = RmHigh r ∧
  mmx_operand (RmMem a) = RmMem a
End

(* Packed MMX forms check pending #MF, zero TOP, mark all tags valid,
   and set the destination's high 16 bits to 0xFFFF. *)
Definition decode_mmx_packed_def:
  decode_mmx_packed bits bytes op rest =
    case op of
      NONE => Rejected
    | SOME packed =>
        case decode_modrm bits rest of
          Decoded (d, src) n => Decoded (X87Instr (MmxPacked packed (w2w d) (mmx_operand src))) (bytes + n)
        | other => unmatched other
End

Definition sha_opcode_def:
  sha_opcode (op:word8) =
    ALOOKUP [(0xC8w,SHA1NEXTE); (0xC9w,SHA1MSG1); (0xCAw,SHA1MSG2);
             (0xCBw,SHA256RNDS2); (0xCCw,SHA256MSG1); (0xCDw,SHA256MSG2)] op
End

Definition gfni_affine_opcode_def:
  gfni_affine_opcode (op:word8) =
    ALOOKUP [(0xCEw,GF2P8AFFINEQB); (0xCFw,GF2P8AFFINEINVQB)] op
End

Definition vnni_opcode_def:
  vnni_opcode (op:word8) =
    ALOOKUP [(0x50w,VPDPBUSD); (0x51w,VPDPBUSDS);
             (0x52w,VPDPWSSD); (0x53w,VPDPWSSDS)] op
End

Definition decode_sse_def:
  decode_sse (p:word8) pf [] = Truncated ∧
  decode_sse p pf (b::rest) =
    let bits = modrm_bits pf;
        sz = if word_bit 3 pf.rex then S64 else S32;
        ps = (p = 0w ∨ p = 0x66w);
        mov = vec_move_opcode p b;
        sd = fp_arith_opcode b;
        fp = if p = 0w then PS else if p = 0x66w then PD else if p = 0xF3w then SS else SD
    in
      if IS_SOME (pbinop_opcode p b) then
        (case decode_modrm bits rest of
           Decoded (d, src) n => Decoded (SseInstr (Pbinop (THE (pbinop_opcode p b)) d src)) (2 + n)
         | other => unmatched other)
      else if p = 0w ∧ IS_SOME (mmx_packed_opcode b) then
        decode_mmx_packed bits 2 (mmx_packed_opcode b) rest
      else if ps ∧ (b = 0x2Aw ∨ b = 0x2Cw ∨ b = 0x2Dw) then
        (case decode_modrm bits rest of
           Decoded (d, src) n =>
             (* CVTPI2PS/PD from memory skips the #MF check and preserves x87.
                The other forms check #MF, zero TOP and mark all tags valid.
                The XMM-to-MMX forms set the destination's high bits to 0xFFFF. *)
             Decoded (if b = 0x2Aw then (X87Instr (CvtPi2Xmm (p = 0x66w) d (mmx_operand src)))
                      else (X87Instr (CvtXmm2Pi (p = 0x66w) (b = 0x2Cw) (w2w d) src))) (2 + n)
         | other => unmatched other)
      else if p = 0xF2w ∧ (IS_SOME sd ∨ b = 0x2Aw ∨ b = 0x2Cw ∨ b = 0x2Dw) then
        (case decode_modrm bits rest of
           Decoded (d, src) n =>
             Decoded (case sd of SOME op => (SseInstr (ScalarSD op d src))
                       | NONE => if b = 0x2Aw then (SseInstr (CvtSI2SD sz d src))
                                 else (SseInstr (CvtSD2SI (b = 0x2Cw) sz d src))) (2 + n)
         | other => unmatched other)
      else if IS_SOME sd then
        (case decode_modrm bits rest of
           Decoded (d, src) n => Decoded (SseInstr (FpArithmetic fp (FpArith (THE sd)) d src)) (2 + n)
         | other => unmatched other)
      else if (p = 0w ∨ p = 0xF3w) ∧ (b = 0x52w ∨ b = 0x53w) then
        (case decode_modrm bits rest of
           Decoded (d, src) n =>
             Decoded (SseInstr (FpApprox (if b = 0x52w then Rsqrt else Rcp) (p = 0xF3w) d src)) (2 + n)
         | other => unmatched other)
      else if (p = 0x66w ∨ p = 0xF2w) ∧ (b = 0x7Cw ∨ b = 0x7Dw ∨ b = 0xD0w) then
        (case decode_modrm bits rest of
           Decoded (d, src) n =>
             Decoded (SseInstr (FpArithmetic (if p = 0x66w then PD else PS)
                        (if b = 0xD0w then FpAddSub else FpHorizontal (b = 0x7Dw)) d src)) (2 + n)
         | other => unmatched other)
      else if p = 0xF3w ∧ (b = 0x2Aw ∨ b = 0x2Cw ∨ b = 0x2Dw) then
        (case decode_modrm bits rest of
           Decoded (d, src) n =>
             Decoded (if b = 0x2Aw then (SseInstr (CvtSI2SS sz d src)) else (SseInstr (CvtSS2SI (b = 0x2Cw) sz d src))) (2 + n)
         | other => unmatched other)
      else if b = 0x5Aw ∨ b = 0x5Bw ∧ p ≠ 0xF2w then
        (case decode_modrm bits rest of
           Decoded (d, src) n =>
             Decoded (SseInstr (FpConvert
               (if b = 0x5Aw then
                  case fp of PS => CvtPS2PD | PD => CvtPD2PS | SS => CvtSS2SD | SD => CvtSD2SS
                else if p = 0w then CvtDQ2PS else CvtPS2DQ (p = 0xF3w)) d src)) (2 + n)
         | other => unmatched other)
      else if b = 0xE6w ∧ p ≠ 0w then
        (case decode_modrm bits rest of
           Decoded (d, src) n =>
             Decoded (if p = 0xF3w then (SseInstr (CvtDQ2PD d src)) else (SseInstr (CvtPD2DQ (p = 0x66w) d src))) (2 + n)
         | other => unmatched other)
      else if b = 0xC2w then
        (case modrm_imm bits 1 rest of
           Decoded (d, src, imm) n => Decoded (SseInstr (FpBinary fp (FpCmp (w2w imm)) d src)) (2 + n)
         | other => unmatched other)
      else if b = 0x5Dw ∨ b = 0x5Fw then
        (case decode_modrm bits rest of
           Decoded (d, src) n => Decoded (SseInstr (FpBinary fp (if b = 0x5Dw then FpMin else FpMax) d src)) (2 + n)
         | other => unmatched other)
      else if ps ∧ (b = 0x2Ew ∨ b = 0x2Fw) then
        (case decode_modrm bits rest of
           Decoded (d, src) n => Decoded (SseInstr (Comis (p = 0x66w) (word_bit 0 b) d src)) (2 + n)
         | other => unmatched other)
      (* PSHUFW checks #MF, zeroes TOP, marks all tags valid and writes
         the MMX destination with high bits 0xFFFF. *)
      else if b = 0x70w then
        (case modrm_imm bits 1 rest of
           Decoded (d, src, imm) n =>
             Decoded (if p = 0w then (X87Instr (MmxPackedImm PSHUFW (w2w d) (mmx_operand src) (w2w imm)))
                      else (SseInstr (PbinopImm (pshuf_opcode p) d src (w2w imm)))) (2 + n)
         | other => unmatched other)
      else if IS_SOME mov then
        (case mov of
           SOME (save, aligned, mem_only) =>
             (case decode_vec_move (λaligned r a. SseInstr (VecLoad aligned r a))
               (λaligned a r. SseInstr (VecStore aligned a r))
               (λd s. SseInstr (VecMov d s)) bits save aligned mem_only rest of
                Decoded i n => Decoded i (2 + n)
              | other => unmatched other)
         | NONE => Rejected)
      else if (p = 0xF3w ∨ p = 0xF2w) ∧ (b = 0x10w ∨ b = 0x11w) then
        (let ssz = if p = 0xF3w then S32 else S64; op = if p = 0xF3w then MOVSS else MOVSD in
           case decode_modrm bits rest of
             Decoded (x, RmMem a) n =>
               Decoded (if b = 0x10w then (SseInstr (MovdXmm ssz x (RmMem a))) else (SseInstr (Pextr ssz (RmMem a) x 0w))) (2 + n)
           | Decoded (x, RmReg y) n =>
               Decoded (if b = 0x10w then (SseInstr (Pbinop op x (RmReg y))) else (SseInstr (Pbinop op y (RmReg x)))) (2 + n)
           | other => unmatched other)
      else if ps ∧ (b = 0x12w ∨ b = 0x13w ∨ b = 0x16w ∨ b = 0x17w) then
        (let hi = word_bit 2 b in
           case decode_modrm bits rest of
             Decoded (x, RmMem a) n =>
               Decoded (if word_bit 0 b then (SseInstr (Pextr S64 (RmMem a) x (if hi then 1w else 0w)))
                        else (SseInstr (Pinsr S64 x (RmMem a) (if hi then 1w else 0w)))) (2 + n)
           | Decoded (x, RmReg y) n =>
               if p = 0x66w ∨ word_bit 0 b then Rejected
               else Decoded (SseInstr (Pbinop (if hi then MOVLHPS else MOVHLPS) x (RmReg y))) (2 + n)
           | other => unmatched other)
      else if ps ∧ b = 0xC6w then
        (case modrm_imm bits 1 rest of
           Decoded (d, src, imm) n =>
             Decoded (SseInstr (PbinopImm (if p = 0w then SHUFPS else SHUFPD) d src (w2w imm))) (2 + n)
         | other => unmatched other)
      else if ps ∧ b = 0x50w then
        (case decode_reg_modrm bits rest of
           Decoded (r, RmReg x) n => Decoded (SseInstr (Movmsk (if p = 0w then S32 else S64) r x)) (2 + n)
         | other => unmatched other)
      (* MMX immediate shifts take the same transition as PSHUFW. *)
      else if ps ∧ (b = 0x71w ∨ b = 0x72w ∨ b = 0x73w) then
        (case decode_reg_modrm bits rest of
           Decoded (d, RmReg x) n =>
             (case pshift_digit b (w2w d) of
                NONE => Rejected
              | SOME op =>
                  if p = 0w ∧ (op = Srldq ∨ op = Slldq) then Rejected
                  else
                    (case DROP n rest of
                       imm::_ =>
                         Decoded (if p = 0w then (X87Instr (MmxShift (packed_shift_op op) (w2w x) imm))
                                  else (SseInstr (PshiftImm (packed_shift_op op) x imm))) (3 + n)
                     | [] => Truncated))
         | other => unmatched other)
      else if p = 0x66w ∧ b = 0x6Ew then
        (case decode_modrm bits rest of
           Decoded (x, src) n => Decoded (SseInstr (MovdXmm sz x src)) (2 + n)
         | other => unmatched other)
      else if p = 0x66w ∧ b = 0x7Ew then
        (case decode_modrm bits rest of
           Decoded (x, dst) n => Decoded (SseInstr (Pextr sz dst x 0w)) (2 + n)
         | other => unmatched other)
      else if p = 0x66w ∧ b = 0xD6w then
        (case decode_modrm bits rest of
           Decoded (x, RmReg y) n => Decoded (SseInstr (Pbinop MOVQ y (RmReg x))) (2 + n)
         | Decoded (x, dst) n => Decoded (SseInstr (Pextr S64 dst x 0w)) (2 + n)
         | other => unmatched other)
      (* Both moves check #MF, zero TOP and mark all tags valid.
         MOVDQ2Q writes the MMX destination with high bits 0xFFFF. *)
      else if (p = 0xF2w ∨ p = 0xF3w) ∧ b = 0xD6w then
        (case decode_reg_modrm bits rest of
           Decoded (d, RmReg r) n =>
             Decoded (if p = 0xF2w then (X87Instr (Movdq2q (w2w d) r)) else (X87Instr (Movq2dq d (w2w r)))) (2 + n)
         | other => unmatched other)
      (* MOVNTQ checks #MF, zeroes TOP and marks all tags valid.
         Its destination is memory. *)
      else if p = 0w ∧ b = 0xE7w then
        (case decode_modrm bits rest of
           Decoded (r, RmMem a) n => Decoded (X87Instr (MmxStoreQ (RmMem a) (w2w r))) (2 + n)
         | other => unmatched other)
      (* MMX PINSRW checks #MF, zeroes TOP, marks all tags valid and
         writes the MMX destination with high bits 0xFFFF. *)
      else if ps ∧ b = 0xC4w then
        (case modrm_imm bits 1 rest of
           Decoded (x, src, imm) n => Decoded (if p = 0w then (X87Instr (MmxInsert (w2w x) src (w2w imm)))
                      else (SseInstr (Pinsr S16 x src (w2w imm)))) (2 + n)
         | other => unmatched other)
      (* MMX PEXTRW, PMOVMSKB and MASKMOVQ check #MF, zero TOP and
         mark all tags valid. Their destinations are GPRs or memory. *)
      else if ps ∧ (b = 0xC5w ∨ b = 0xD7w ∨ b = 0xF7w) then
        (case decode_reg_modrm bits rest of
           Decoded (r, RmReg x) n =>
             if b = 0xD7w then
               Decoded (if p = 0w then (X87Instr (MmxMovmsk r (w2w x))) else (SseInstr (Movmsk S8 r x))) (2 + n)
             else if b = 0xF7w then
               Decoded (if p = 0w then (X87Instr (MmxMaskmov pf.addr32 pf.seg (w2w r) (w2w x)))
                        else (SseInstr (Maskmov pf.addr32 pf.seg r x))) (2 + n)
             else
               (case DROP n rest of
                  imm::_ => Decoded (if p = 0w then (X87Instr (MmxExtract r (w2w x) imm))
                                     else (SseInstr (Pextr S16 (RmReg r) x imm))) (3 + n)
                | [] => Truncated)
         | other => unmatched other)
      else if p = 0w ∧ b = 0xC3w then
        (case decode_modrm bits rest of
           Decoded (r, RmMem a) n => Decoded (Mov sz (RmMem a) (RmReg r)) (2 + n)
         | other => unmatched other)
      else if p = 0w ∧ b = 0x38w then
        (case rest of
           [] => Truncated
         | op::rest' =>
             case sha_opcode op of
               SOME sh =>
                 (case decode_modrm bits rest' of
                    Decoded (d, src) n => Decoded (SimdExt (Sha sh d src 0w)) (3 + n)
                  | other => unmatched other)
             | NONE =>
                 if op ≤₊ 0x0Bw ∨ 0x1Cw ≤₊ op ∧ op ≤₊ 0x1Ew then
                   decode_mmx_packed bits 3 (pbinop_0f38 op) rest'
                 else Rejected)
      (* MMX PALIGNR checks #MF, zeroes TOP, marks all tags valid and
         writes the MMX destination with high bits 0xFFFF. *)
      else if p = 0w ∧ b = 0x3Aw then
        (case rest of
           [] => Truncated
         | op::rest' =>
             if op ≠ 0x0Fw ∧ op ≠ 0xCCw then Rejected
             else case modrm_imm bits 1 rest' of
                    Decoded (x, rm, imm) n =>
                      Decoded (if op = 0xCCw then SimdExt (Sha SHA1RNDS4 x rm (w2w imm))
                               else (X87Instr (MmxPackedImm PALIGNR (w2w x) (mmx_operand rm) (w2w imm)))) (3 + n)
                  | other => unmatched other)
      else if p = 0x66w ∧ b = 0x38w then
        (case rest of
           [] => Truncated
         | op::rest' =>
             if IS_SOME (pbinop_0f38 op) ∨ op = 0x10w ∨ op = 0x14w ∨ op = 0x15w ∨ op = 0x17w ∨
                IS_SOME (aes_opcode op) ∨ op = 0xCFw then
               (case decode_modrm bits rest' of
                  Decoded (d, src) n =>
                    Decoded (if IS_SOME (pbinop_0f38 op) then (SseInstr (Pbinop (THE (pbinop_0f38 op)) d src))
                             else if op = 0x10w then (SseInstr (Pblendvb S8 d src))
                             else if op = 0x14w then (SseInstr (Pblendvb S32 d src))
                             else if op = 0x15w then (SseInstr (Pblendvb S64 d src))
                             else if op = 0x17w then (SseInstr (Ptest d src))
                             else if op = 0xCFw then SimdExt (Gfni GF2P8MULB d src 0w)
                             else (SseInstr (AesRound (THE (aes_opcode op)) d src))) (3 + n)
                | other => unmatched other)
             else if op = 0x2Aw then
               (case decode_modrm bits rest' of
                  Decoded (x, RmMem a) n => Decoded (SseInstr (VecLoad T x a)) (3 + n)
                | Decoded _ _ => Rejected
                | other => unmatched other)
             else Rejected)
      else if p = 0x66w ∧ b = 0x3Aw then
        (case rest of
           [] => Truncated
         | op::rest' =>
             let lane_sz = lane_move_opcode sz op
             in
               if 0x08w ≤₊ op ∧ op ≤₊ 0x0Bw ∨ op = 0x40w ∨ op = 0x41w then
                 (case modrm_imm bits 1 rest' of
                    Decoded (d, src, imm) n =>
                      Decoded (if word_bit 6 op then
                                 (SseInstr (FpArithmetic (if word_bit 0 op then PD else PS) (FpDot (w2w imm)) d src))
                               else (SseInstr (FpArithmetic
                                      (if word_bit 1 op then
                                         if word_bit 0 op then SD else SS
                                       else if word_bit 0 op then PD else PS)
                                      (FpRound (w2w imm)) d src))) (3 + n)
                  | other => unmatched other)
               else if 0x60w ≤₊ op ∧ op ≤₊ 0x63w then
                 (case modrm_imm bits 1 rest' of
                    Decoded (x, rm, imm) n =>
                      Decoded (SseInstr (Pcmpstr (if op ≤₊ 0x61w then SOME sz else NONE) (word_bit 0 op)
                                       x rm (w2w imm))) (3 + n)
                  | other => unmatched other)
               else if IS_SOME (pimm_0f3a op) ∨ IS_SOME lane_sz ∨ IS_SOME (gfni_affine_opcode op) then
                 (case modrm_imm bits 1 rest' of
                    Decoded (x, rm, imm) n =>
                      Decoded (case pimm_0f3a op of
                                 SOME iop => (SseInstr (PbinopImm iop x rm (w2w imm)))
                               | NONE =>
                                   case gfni_affine_opcode op of
                                     SOME gf => SimdExt (Gfni gf x rm (w2w imm))
                                   | NONE =>
                                       if op <₊ 0x20w then (SseInstr (Pextr (THE lane_sz) rm x (w2w imm)))
                                       else (SseInstr (Pinsr (THE lane_sz) x rm (w2w imm)))) (3 + n)
                  | other => unmatched other)
               else Rejected)
      else Rejected
End

(* 0F 38 F0, F1 and F6 after the prefixes, with the bytes from F0, F1 or F6
   on and the number of bytes from the 0F on: MOVBE (no repeat prefix, a
   memory operand), CRC32 (F2: a byte source from F0, a full-size one from
   F1) and ADCX (66) or ADOX (F3, with or without 66). *)
Definition decode_0f38_def:
  decode_0f38 pf [] = Truncated ∧
  decode_0f38 pf (c::rest) =
    let rex = pf.rex; bits = modrm_bits pf; sz = op_size pf in
      if c = 0xF6w then
        (if pf.rep = 0xF2w ∨ ¬pf.opsize ∧ pf.rep ≠ 0xF3w then Rejected
         else case modrm_imm bits 0 rest of
                Decoded (reg, rm, _) n =>
                  Decoded (Adx (pf.rep = 0xF3w) (if word_bit 3 rex then S64 else S32) reg rm) (3 + n)
              | other => unmatched other)
      else if pf.rep = 0xF2w then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n =>
             Decoded (if c = 0xF0w then Crc32 S8 reg (sized S8 rex rm) else Crc32 sz reg rm) (3 + n)
         | other => unmatched other)
      else if pf.rep = 0xF3w then Rejected
      else
        case decode_modrm bits rest of
          Decoded (reg, RmMem a) n =>
            Decoded (if c = 0xF0w then Movbe sz (RmReg reg) (RmMem a)
                     else Movbe sz (RmMem a) (RmReg reg)) (3 + n)
        | other => unmatched other
End

(* MOVD and MOVQ check #MF, zero TOP and mark all tags valid.
   An MMX destination gets high bits 0xFFFF. REX can extend a memory
   address or a GPR, while the MMX index remains three bits. *)
Definition decode_mmx_move_def:
  decode_mmx_move pf b rest =
    let sz = if word_bit 3 pf.rex then S64 else S32 in
      case decode_modrm (modrm_bits pf) rest of
        Decoded (r, src) n =>
          let mm = w2w r in
            Decoded
              (if b = 0x6Ew then (X87Instr (MmxLoad sz mm src))
               else if b = 0x7Ew then (X87Instr (MmxStore sz src mm))
               else if b = 0x6Fw then (X87Instr (MmxLoadQ mm (mmx_operand src)))
               else (X87Instr (MmxStoreQ (mmx_operand src) mm))) (2 + n)
      | other => unmatched other
End

(* The two-byte opcodes 0F b after the prefixes, with the bytes from b on
   and the number of bytes from the 0F on. A repeat prefix is ignored where
   the opcode doesn't use it; the vector forms take F2 or F3 as their
   mandatory prefix, or else 66. *)
Definition decode_0f_def:
  decode_0f pf [] = Truncated ∧
  decode_0f pf (b::rest) =
    let rex = pf.rex; bits = modrm_bits pf; sz = op_size pf;
        bsz = if word_bit 0 b then sz else S8
    in
      if b = 0x38w ∧ (case rest of c::_ => c = 0xF0w ∨ c = 0xF1w ∨ c = 0xF6w | [] => T) then
        decode_0f38 pf rest
      (* The hint NOPs and the SSE prefetches (0F 18 /0..3 with a memory
         operand, which never fault), except PREFETCHW (0F 0D with a memory
         operand), CLDEMOTE (0F 1C /0 with a memory operand and no 66, F2 or
         F3) and RDSSP (F3 0F 1E /1 with a register operand). *)
      else if b = 0x0Dw ∨ 0x18w ≤₊ b ∧ b ≤₊ 0x1Fw then
        (case rest of
           [] => Truncated
         | m::_ =>
             let d = (5 >< 3) m : word3; mem = ((7 >< 6) m ≠ (3w:word2)) in
               if b = 0x0Dw ∧ mem ∨
                  b = 0x1Cw ∧ mem ∧ d = 0w ∧ ¬pf.opsize ∧ pf.rep = 0w ∨
                  b = 0x1Ew ∧ ¬mem ∧ d = 1w ∧ pf.rep = 0xF3w
               then Rejected
               else case modrm_imm bits 0 rest of
                      Decoded _ n => Decoded Nop (2 + n)
                    | other => unmatched other)
      else if ¬pf.opsize ∧ pf.rep = 0w ∧
              (b = 0x6Ew ∨ b = 0x6Fw ∨ b = 0x7Ew ∨ b = 0x7Fw) then
        decode_mmx_move pf b rest
      (* EMMS checks pending #MF, clears TOP and empties all tags. *)
      else if b = 0x77w ∧ ¬pf.opsize ∧ pf.rep = 0w then Decoded (X87Instr Emms) 2
      else if b = 0xAEw ∧ pf.rep = 0xF3w then
        (case rest of
           [] => Truncated
         | m::_ =>
             let d = (5 >< 3) m : word3;
                 seg = if word_bit 0 d then GS else FS;
                 r = reg_num (word_bit 0 rex) ((2 >< 0) m);
                 wide = word_bit 3 rex
             in
               if (7 >< 6) m ≠ (3w:word2) ∨ word_bit 2 d then Rejected
               else Decoded (if word_bit 1 d then WriteSegBase seg wide r
                             else ReadSegBase seg wide r) 3)
      else if b = 0xAEw ∧ ¬pf.opsize ∧ pf.rep = 0w then
        (case rest of
           [] => Truncated
         | m::_ =>
             let d = (5 >< 3) m : word3 in
             if (7 >< 6) m = (3w:word2) then
               if 5w ≤₊ d then Decoded Nop 3 else Rejected
             else if 4w ≤₊ d then Rejected
             else case decode_modrm bits rest of
                    Decoded (_, RmMem a) n =>
                      let wide = word_bit 3 rex in
                        Decoded (if d = 0w then (X87Instr (FxSave wide a))
                                 else if d = 1w then (X87Instr (FxRestore wide a))
                                 else if d = 2w then (SseInstr (Ldmxcsr a)) else (SseInstr (Stmxcsr a))) (2 + n)
                  | other => unmatched other)
      else if b && 0xF0w = 0x40w then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n => Decoded (Cmov (w2w b) sz reg rm) (2 + n)
         | other => unmatched other)
      else if b && 0xF0w = 0x80w then
        (if pf.opsize then Rejected
         else case immediate 4 rest of
                Decoded d n => Decoded (Jcc (w2w b) d) (2 + n)
              | other => unmatched other)
      else if b && 0xF0w = 0x90w then
        (case modrm_imm bits 0 rest of
           Decoded (_, rm, _) n => Decoded (Setcc (w2w b) (sized S8 rex rm)) (2 + n)
         | other => unmatched other)
      else if b = 0xA3w ∨ b = 0xABw ∨ b = 0xB3w ∨ b = 0xBBw then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n => Decoded (Bt (bt_op ((4 >< 3) b)) sz rm reg) (2 + n)
         | other => unmatched other)
      else if b = 0xBAw then
        (case reg_field rest of
           NONE => Truncated
         | SOME d =>
             if ¬word_bit 2 d then Rejected
             else case modrm_imm bits 1 rest of
                    Decoded (reg, rm, v) n => Decoded (BtImm (bt_op (w2w d)) sz rm (w2w v)) (2 + n)
                  | other => unmatched other)
      else if b = 0xA4w ∨ b = 0xA5w ∨ b = 0xACw ∨ b = 0xADw then
        (case modrm_imm bits (if word_bit 0 b then 0 else 1) rest of
           Decoded (reg, rm, v) n =>
             Decoded (ShiftDouble (b <₊ 0xA8w) sz rm reg (if word_bit 0 b then NONE else SOME (w2w v)))
                     (2 + n)
         | other => unmatched other)
      else if b = 0xAFw then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n => Decoded (Imul sz reg rm NONE) (2 + n)
         | other => unmatched other)
      else if b = 0xB0w ∨ b = 0xB1w ∨ b = 0xC0w ∨ b = 0xC1w then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n =>
             let d = sized bsz rex rm; s = sized bsz rex (RmReg reg) in
               Decoded (if b <₊ 0xC0w then Cmpxchg bsz d s else Xadd bsz d s) (2 + n)
         | other => unmatched other)
      else if b = 0xB6w ∨ b = 0xB7w ∨ b = 0xBEw ∨ b = 0xBFw then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n =>
             Decoded (if word_bit 0 b then Movx (word_bit 3 b) sz S16 reg rm
                      else Movx (word_bit 3 b) sz S8 reg (sized S8 rex rm)) (2 + n)
         | other => unmatched other)
      else if b = 0xB8w ∨ b = 0xBCw ∨ b = 0xBDw then
        (if b = 0xB8w ∧ pf.rep ≠ 0xF3w then Rejected
         else case modrm_imm bits 0 rest of
                Decoded (reg, rm, _) n =>
                  Decoded (if pf.rep = 0xF3w then
                             BitCount (if b = 0xBCw then TZCNT else if b = 0xBDw then LZCNT else POPCNT)
                                      sz reg rm
                           else BitScan (b = 0xBDw) sz reg rm) (2 + n)
              | other => unmatched other)
      else if b = 0xC7w then
        (case rest of
           [] => Truncated
         | c::_ =>
             if (5 >< 3) c ≠ (1w:word3) ∨ (7 >< 6) c = (3w:word2) then Rejected
             else case decode_modrm bits rest of
                    Decoded (_, RmMem a) n => Decoded (Cmpxchg2 (word_bit 3 rex) a) (2 + n)
                  | other => unmatched other)
      else if b && 0xF8w = 0xC8w then Decoded (Bswap sz (reg_num (word_bit 0 rex) (w2w b))) 2
      else decode_sse (if pf.rep ≠ 0w then pf.rep else if pf.opsize then 0x66w else 0w) pf (b::rest)
End

Datatype:
  vex_prefix = <| mmap : word5; r : bool; x : bool; b : bool; w : bool;
                 vvvv : word4; l : bool; pp : word2 |>
End

(* C5 implies map 0F, W=0, X=B=0. Store the decoded (inverted) vvvv. *)
Definition decode_vex_prefix_def:
  decode_vex_prefix short [] = Truncated ∧
  decode_vex_prefix short (b1::rest) =
    if short then
      Decoded <| mmap := 1w; r := ¬word_bit 7 b1; x := F; b := F;
                 w := F; vvvv := ¬((6 >< 3) b1); l := word_bit 2 b1;
                 pp := (1 >< 0) b1 |> 2
    else
      let mmap = (4 >< 0) b1 : word5 in
        if mmap ≠ 1w ∧ mmap ≠ 2w ∧ mmap ≠ 3w then Rejected
        else
          case rest of
            [] => Truncated
          | b2::_ =>
              Decoded <| mmap := mmap; r := ¬word_bit 7 b1; x := ¬word_bit 6 b1;
                         b := ¬word_bit 5 b1; w := word_bit 7 b2;
                         vvvv := ¬((6 >< 3) b2); l := word_bit 2 b2;
                         pp := (1 >< 0) b2 |> 3
End

Definition decode_vex_bmi_def:
  decode_vex_bmi vex bits op modrm =
    let pp = vex.pp; v = vex.vvvv; sz = if vex.w then S64 else S32 in
      if vex.l then Rejected
      else if vex.mmap = 3w then
        (if op ≠ 0xF0w ∨ pp ≠ 3w ∨ v ≠ 0w then Rejected
         else case modrm_imm bits 1 modrm of
                Decoded (d, src, imm) n => Decoded (Rorx sz d src (w2w imm)) n
              | other => unmatched other)
      else if vex.mmap ≠ 2w then Rejected
      else if op = 0xF6w ∧ pp = 3w ∨ op = 0xF7w ∨ op = 0xF5w ∧ pp ≠ 1w ∨
              op = 0xF2w ∧ pp = 0w then
        (case modrm_imm bits 0 modrm of
           Decoded (d, src, _) n =>
             Decoded (if op = 0xF6w then Mulx sz d v src
                      else if op = 0xF7w then
                        (if pp = 0w then Bextr sz d src v
                         else ShiftX (if pp = 1w then SHL else if pp = 3w then SHR else SAR)
                                     sz d src v)
                      else if op = 0xF5w then
                        (if pp = 0w then Bzhi sz d src v
                         else Pdep (if pp = 3w then PDEP else PEXT) sz d v src)
                      else Andn sz d v src) n
         | other => unmatched other)
      else if op = 0xF3w ∧ pp = 0w then
        (case reg_field modrm of
           NONE => Truncated
         | SOME g =>
             if g ≠ 1w ∧ g ≠ 2w ∧ g ≠ 3w then Rejected
             else case modrm_imm bits 0 modrm of
                    Decoded (_, src, _) n =>
                      Decoded (Bls (if g = 1w then BLSR else if g = 2w then BLSMSK else BLSI)
                                   sz v src) n
                  | other => unmatched other)
      else Rejected
End

Definition vex_vl_def:
  vex_vl vex = if vex.l then V256 else V128
End

Definition vex_pp_def:
  vex_pp (pp:word2) : word8 =
    if pp = 1w then 0x66w else if pp = 2w then 0xF3w else if pp = 3w then 0xF2w else 0w
End

Definition vex_widen_def:
  vex_widen op ⇔
    op = PMOVSXBW ∨ op = PMOVSXBD ∨ op = PMOVSXBQ ∨
    op = PMOVSXWD ∨ op = PMOVSXWQ ∨ op = PMOVSXDQ ∨
    op = PMOVZXBW ∨ op = PMOVZXBD ∨ op = PMOVZXBQ ∨
    op = PMOVZXWD ∨ op = PMOVZXWQ ∨ op = PMOVZXDQ
End

Definition vex_pbinop_unary_def:
  vex_pbinop_unary op ⇔
    vex_widen op ∨ op = PABSB ∨ op = PABSW ∨ op = PABSD ∨ op = PHMINPOSUW ∨
    op = AESIMC ∨ op = MOVQ ∨ op = MOVDDUP ∨ op = MOVSLDUP ∨ op = MOVSHDUP
End

Definition vex_pbinop_xmm_def:
  vex_pbinop_xmm op ⇔
    op = PHMINPOSUW ∨ op = AESIMC ∨ op = MOVQ ∨ op = MOVSS ∨ op = MOVSD ∨
    op = MOVHLPS ∨ op = MOVLHPS
End

Definition vex_pimm_xmm_def:
  vex_pimm_xmm op ⇔ op = AESKEYGENASSIST ∨ op = INSERTPS
End

Definition vex_rm_def:
  vex_rm make bits rest =
    case decode_modrm bits rest of
      Decoded (d, src) n => Decoded (make d src) n
    | other => unmatched other
End

Definition vex_imm_def:
  vex_imm make bits rest =
    case modrm_imm bits 1 rest of
      Decoded (d, src, imm) n => Decoded (make d src (w2w imm:word8)) n
    | other => unmatched other
End

Definition vex_mem_def:
  vex_mem make bits rest =
    case decode_modrm bits rest of
      Decoded (r, RmMem a) n => Decoded (make r a) n
    | other => unmatched other
End

Definition decode_vsib_def:
  decode_vsib (r,x,b,a32,seg) mask [] = Truncated ∧
  decode_vsib (r,x,b,a32,seg) mask (modrm::rest) =
    let md = (7 >< 6) modrm : word2;
        dst = reg_num r ((5 >< 3) modrm)
    in
      if md = 3w ∨ (2 >< 0) modrm ≠ (4w:word3) ∨ dst = mask then Rejected
      else case rest of
        [] => Truncated
      | sib::bytes =>
          let idx = reg_num x ((5 >< 3) sib);
              base = (2 >< 0) sib : word3;
              no_base = (md = 0w ∧ base = 5w)
          in
            if idx = dst ∨ idx = mask then Rejected
            else case displacement (if no_base then 2w else md) bytes of
              Decoded disp n =>
                Decoded (dst, <| vbase := if no_base then NONE else SOME (reg_num b base);
                                vindex := idx; vscale := (7 >< 6) sib; vdisp := disp;
                                vaddr32 := a32; vseg := seg |>) (2 + n)
            | other => unmatched other
End

Definition vex_gather_shape_def:
  vex_gather_shape F F F = GatherDD128 ∧
  vex_gather_shape F F T = GatherDQ128 ∧
  vex_gather_shape F T F = GatherQD128 ∧
  vex_gather_shape F T T = GatherQQ128 ∧
  vex_gather_shape T F F = GatherDD256 ∧
  vex_gather_shape T F T = GatherDQ256 ∧
  vex_gather_shape T T F = GatherQD256 ∧
  vex_gather_shape T T T = GatherQQ256
End

Definition decode_vex_broadcast_def:
  decode_vex_broadcast vex bits op rest =
    let vl = vex_vl vex in
      if vex.w ∨ vex.vvvv ≠ 0w then Rejected
      else if op = 0x78w then vex_rm (λd src. AvxInstr (VBroadcast vl BroadcastB d src)) bits rest
      else if op = 0x79w then vex_rm (λd src. AvxInstr (VBroadcast vl BroadcastW d src)) bits rest
      else if op = 0x18w ∨ op = 0x58w then vex_rm (λd src. AvxInstr (VBroadcast vl BroadcastD d src)) bits rest
      else if op = 0x59w ∨ op = 0x19w ∧ vex.l then vex_rm (λd src. AvxInstr (VBroadcast vl BroadcastQ d src)) bits rest
      else if (op = 0x1Aw ∨ op = 0x5Aw) ∧ vex.l then
        vex_mem (λd a. AvxInstr (VBroadcast128 d a)) bits rest
      else Rejected
End

Definition decode_vex_lanes_0f38_def:
  decode_vex_lanes_0f38 vex bits op rest =
    let vl = vex_vl vex; v = vex.vvvv; w = vex.w in
      if (op = 0x16w ∨ op = 0x36w) ∧ vex.l ∧ ¬w then
        vex_rm (λd src. AvxInstr (VPerm32 d v src)) bits rest
      else if (op = 0x0Cw ∨ op = 0x0Dw) ∧ ¬w then
        vex_rm (λd src. AvxInstr (VPermil vl (if word_bit 0 op then PermilQ else PermilD) d v src)) bits rest
      else if (op = 0x0Ew ∨ op = 0x0Fw) ∧ ¬w ∧ v = 0w then
        vex_rm (λd src. AvxInstr (VTest vl (if word_bit 0 op then TestQ else TestD) d src)) bits rest
      else if op = 0x45w ∨ op = 0x47w ∨ op = 0x46w ∧ ¬w then
        let sh = if op = 0x46w then SarvD
                 else if op = 0x47w then (if w then ShlvQ else ShlvD)
                 else if w then ShrvQ else ShrvD in
          vex_rm (λd src. AvxInstr (VShiftVar vl sh d v src)) bits rest
      else if (op = 0x8Cw ∨ op = 0x8Ew) ∨ (op && 0xFCw = 0x2Cw ∧ ¬w) then
        let width = if w ∨ word_bit 0 op then MaskQ else MaskD in
          vex_mem (λr a. if word_bit 1 op then (AvxInstr (VMaskStore vl width a v r))
                         else (AvxInstr (VMaskLoad vl width r v a))) bits rest
      else decode_vex_broadcast vex bits op rest
End

Definition decode_vex_lanes_0f3a_def:
  decode_vex_lanes_0f3a vex bits op rest =
    let vl = vex_vl vex; v = vex.vvvv in
      if vex.w then
        (if vex.l ∧ v = 0w ∧ (op = 0w ∨ op = 1w) then vex_imm (λd src imm8. AvxInstr (VPerm64 d src imm8)) bits rest
         else Rejected)
      else if op = 2w then vex_imm (λd src imm8. AvxInstr (VPblendd vl d v src imm8)) bits rest
      else if (op = 4w ∨ op = 5w) ∧ v = 0w then
        vex_imm (λd src imm8. AvxInstr (VPermilImm vl (if word_bit 0 op then PermilQ else PermilD) d src imm8)) bits rest
      else if ¬vex.l then Rejected
      else if op = 0x06w ∨ op = 0x46w then vex_imm (λd src imm8. AvxInstr (VPerm2 d v src imm8)) bits rest
      else if op = 0x18w ∨ op = 0x38w then vex_imm (λd src imm8. AvxInstr (VInsert128 d v src imm8)) bits rest
      else if (op = 0x19w ∨ op = 0x39w) ∧ v = 0w then
        vex_imm (λr dst imm. AvxInstr (VExtract128 dst r imm)) bits rest
      else Rejected
End

Definition decode_vex_lanes_def:
  decode_vex_lanes vex bits op rest =
    if vex.pp ≠ 1w then Rejected
    else if vex.mmap = 2w then decode_vex_lanes_0f38 vex bits op rest
    else if vex.mmap = 3w then decode_vex_lanes_0f3a vex bits op rest
    else Rejected
End

Definition decode_vex_packed_def:
  decode_vex_packed vex bits op rest =
    let vl = vex_vl vex; v = vex.vvvv; p = vex_pp vex.pp;
        bin = if vex.mmap = 1w then pbinop_opcode p op
              else if vex.mmap = 2w ∧ p = 0x66w then pbinop_0f38 op else NONE;
        imm = if vex.mmap = 1w then
                (if op = 0x70w ∧ p ≠ 0w then SOME (pshuf_opcode p)
                 else if op = 0xC6w ∧ (p = 0w ∨ p = 0x66w) then
                   SOME (if p = 0w then SHUFPS else SHUFPD) else NONE)
              else if vex.mmap = 3w ∧ p = 0x66w then pimm_0f3a op else NONE
    in
      case bin of
        SOME bop =>
          if vex.l ∧ vex_pbinop_xmm bop ∨ vex_pbinop_unary bop ∧ v ≠ 0w then Rejected
          else vex_rm (λd src. AvxInstr (VPbinop vl bop d v src)) bits rest
      | NONE =>
          case imm of
            SOME iop =>
              if vex.l ∧ vex_pimm_xmm iop ∨
                 (iop = PSHUFD ∨ iop = PSHUFLW ∨ iop = PSHUFHW ∨ iop = AESKEYGENASSIST) ∧ v ≠ 0w
              then Rejected
              else vex_imm (λd src imm8. AvxInstr (VPbinopImm vl iop d v src imm8)) bits rest
          | NONE =>
              if vex.mmap = 1w ∧ p = 0x66w ∧ (op = 0x71w ∨ op = 0x72w ∨ op = 0x73w) then
                (case decode_reg_modrm bits rest of
                   Decoded (group, RmReg src) n =>
                     (case pshift_digit op (w2w group) of
                        SOME sh =>
                          (case DROP n rest of
                             imm8::_ => Decoded (AvxInstr (VPshiftImm vl sh v src imm8)) (n + 1)
                           | [] => Truncated)
                      | NONE => Rejected)
                 | other => unmatched other)
              else if vex.mmap = 2w ∧ p = 0x66w then
                (if op = 0x17w ∧ v = 0w then vex_rm (λd src. AvxInstr (VPtest vl d src)) bits rest
                 else if op = 0xCFw ∧ ¬vex.w then
                   vex_rm (λd src. SimdExt (VGfni vl GF2P8MULB d v src 0w)) bits rest
                 else case (if vex.w then NONE else vnni_opcode op) of
                        SOME dot => vex_rm (λd src. SimdExt (Vnni vl dot d v src)) bits rest
                      | NONE =>
                          case aes_opcode op of
                            SOME aes => vex_rm (λd src. SimdExt (VAesRound vl aes d v src)) bits rest
                          | NONE => Rejected)
              else if vex.mmap = 3w ∧ p = 0x66w then
                (if vex.w then
                   case gfni_affine_opcode op of
                     SOME gf => vex_imm (λd src imm8. SimdExt (VGfni vl gf d v src imm8)) bits rest
                   | NONE => Rejected
                 else if op = 0x4Aw ∨ op = 0x4Bw ∨ op = 0x4Cw then
                   vex_imm (λd src imm8.
                              AvxInstr (VBlendv vl (if op = 0x4Aw then S32 else if op = 0x4Bw then S64 else S8)
                                d v src ((7 >< 4) imm8))) bits rest
                 else Rejected)
              else Rejected
End

Definition decode_vex_scalar_move_def:
  decode_vex_scalar_move vex bits p op rest =
    let v = vex.vvvv; sz = if p = 0xF3w then S32 else S64;
        scalar = if p = 0xF3w then MOVSS else MOVSD;
        direction = word_bit 0 op; high = word_bit 2 op;
        half = if high then 1w else 0w
    in
      case decode_modrm bits rest of
        Decoded (x, RmMem a) n =>
          if p = 0xF2w ∨ p = 0xF3w then
            (if v ≠ 0w then Rejected else
               Decoded (if direction then (SseInstr (Pextr sz (RmMem a) x 0w))
                        else (AvxInstr (VMovdXmm sz x (RmMem a)))) n)
          else if direction then
            (if v ≠ 0w then Rejected else Decoded (SseInstr (Pextr S64 (RmMem a) x half)) n)
          else Decoded (AvxInstr (VPinsr S64 x v (RmMem a) half)) n
      | Decoded (x, RmReg y) n =>
          if p = 0xF2w ∨ p = 0xF3w then
            Decoded (if direction then (AvxInstr (VPbinop V128 scalar y v (RmReg x)))
                     else (AvxInstr (VPbinop V128 scalar x v (RmReg y)))) n
          else if p = 0x66w ∨ direction then Rejected
          else Decoded (AvxInstr (VPbinop V128 (if high then MOVLHPS else MOVHLPS) x v (RmReg y))) n
      | other => unmatched other
End

Definition decode_vex_moves_0f_def:
  decode_vex_moves_0f vex bits p op rest =
    let vl = vex_vl vex; v = vex.vvvv; sz = if vex.w then S64 else S32;
        ps = (p = 0w ∨ p = 0x66w)
    in
      case vec_move_opcode p op of
        SOME (save, aligned, mem_only) =>
          if v ≠ 0w then Rejected
          else decode_vec_move (λaligned r a. AvxInstr (VVecLoad vl aligned r a))
                (λaligned a r. AvxInstr (VVecStore vl aligned a r))
                (λd s. AvxInstr (VVecMov vl d s)) bits save aligned mem_only rest
      | NONE =>
          if (p = 0xF2w ∨ p = 0xF3w) ∧ (op = 0x10w ∨ op = 0x11w) ∨
             ps ∧ ¬vex.l ∧ (op = 0x12w ∨ op = 0x13w ∨ op = 0x16w ∨ op = 0x17w) then
            decode_vex_scalar_move vex bits p op rest
          else if (ps ∧ op = 0x50w ∨ p = 0x66w ∧ op = 0xD7w) ∧ v = 0w then
            (case decode_reg_modrm bits rest of
               Decoded (r, RmReg x) n =>
                 let width = if op = 0xD7w then S8 else if p = 0w then S32 else S64 in
                   Decoded (if vex.l then (AvxInstr (VMovmsk width r x)) else (SseInstr (Movmsk width r x))) n
             | other => unmatched other)
          else if p ≠ 0x66w ∨ vex.l then Rejected
          else if op = 0xC4w then vex_imm (λd src imm8. AvxInstr (VPinsr S16 d v src imm8)) bits rest
          else if v ≠ 0w then Rejected
          else if op = 0x6Ew then vex_rm (λd src. AvxInstr (VMovdXmm sz d src)) bits rest
          else if op = 0x7Ew then vex_rm (λx dst. SseInstr (Pextr sz dst x 0w)) bits rest
          else if op = 0xD6w then
            (case decode_modrm bits rest of
               Decoded (x, RmReg y) n => Decoded (AvxInstr (VPbinop V128 MOVQ y 0w (RmReg x))) n
             | Decoded (x, RmMem a) n => Decoded (SseInstr (Pextr S64 (RmMem a) x 0w)) n
             | other => unmatched other)
          else if op = 0xC5w then
            (case decode_reg_modrm bits rest of
               Decoded (r, RmReg x) n =>
                 (case DROP n rest of
                    imm8::_ => Decoded (SseInstr (Pextr S16 (RmReg r) x imm8)) (n + 1)
                  | [] => Truncated)
             | other => unmatched other)
          else Rejected
End

Definition decode_vex_moves_def:
  decode_vex_moves vex bits op rest =
    if vex.mmap = 1w then decode_vex_moves_0f vex bits (vex_pp vex.pp) op rest
    else if vex.pp ≠ 1w then Rejected
    else if vex.mmap = 2w ∧ op = 0x2Aw ∧ vex.vvvv = 0w then
      decode_vec_move (λaligned r a. AvxInstr (VVecLoad (vex_vl vex) aligned r a))
                (λaligned a r. AvxInstr (VVecStore (vex_vl vex) aligned a r))
                (λd s. AvxInstr (VVecMov (vex_vl vex) d s)) bits F T T rest
    else if vex.mmap = 3w ∧ ¬vex.l then
      (let v = vex.vvvv; sz = if vex.w then S64 else S32 in
         if 0x60w ≤₊ op ∧ op ≤₊ 0x63w ∧ v = 0w then
           vex_imm (λd src imm8. AvxInstr (VPcmpstr (if word_bit 1 op then VImplicit
                             else if vex.w then VExplicit64 else VExplicit32) (word_bit 0 op) d src imm8)) bits rest
         else case lane_move_opcode sz op of
                SOME s =>
                  if op = 0x20w ∨ op = 0x22w then vex_imm (λd src imm8. AvxInstr (VPinsr s d v src imm8)) bits rest
                  else if v = 0w then vex_imm (λx dst imm8. SseInstr (Pextr s dst x imm8)) bits rest
                  else Rejected
              | NONE => Rejected)
    else Rejected
End

Definition vex_fp_format_def:
  vex_fp_format vl (p:word8) =
    if p = 0xF3w then VSs
    else if p = 0xF2w then VSd
    else if p = 0x66w then (if vl = V128 then VPd128 else VPd256)
    else if vl = V128 then VPs128 else VPs256
End

Definition decode_vex_mxcsr_def:
  decode_vex_mxcsr bits [] = Truncated ∧
  decode_vex_mxcsr bits (m::rest) =
    let digit = (5 >< 3) m : word3 in
      if digit ≠ 2w ∧ digit ≠ 3w then Rejected
      else case decode_modrm bits (m::rest) of
             Decoded (_, RmMem a) n =>
               Decoded (if digit = 2w then (SseInstr (Ldmxcsr a)) else (SseInstr (Stmxcsr a))) n
           | other => unmatched other
End

Definition decode_vex_fp_0f_def:
  decode_vex_fp_0f vex bits op rest =
    let p = vex_pp vex.pp; vl = vex_vl vex; v = vex.vvvv;
        scalar = (p = 0xF2w ∨ p = 0xF3w);
        fmt = vex_fp_format vl p;
        arith = fp_arith_opcode op
    in
      case arith of
        SOME a =>
          if a = SqrtSD ∧ ¬scalar ∧ v ≠ 0w then Rejected
          else vex_rm (λd src. AvxInstr (VFpArith fmt a d v src)) bits rest
      | NONE =>
          if op = 0x5Dw ∨ op = 0x5Fw then
            vex_rm (λd src. AvxInstr (VFpMinMax fmt (if op = 0x5Dw then VMin else VMax) d v src)) bits rest
          else if op = 0xC2w then
            vex_imm (λd src imm8. AvxInstr (VFpCmp fmt d v src imm8)) bits rest
          else if ¬scalar ∧ (op = 0x2Ew ∨ op = 0x2Fw) ∧ v = 0w then
            vex_rm (λd src. SseInstr (Comis (p = 0x66w) (word_bit 0 op) d src)) bits rest
          else if (p = 0w ∨ p = 0xF3w) ∧ (op = 0x52w ∨ op = 0x53w) then
            if ¬scalar ∧ v ≠ 0w then Rejected
            else
              let afmt = if scalar then VApproxSs else if vex.l then VApproxPs256 else VApproxPs128 in
                vex_rm (λd src. AvxInstr (VFpApprox afmt (if op = 0x52w then Rsqrt else Rcp) d v src)) bits rest
          else if (p = 0x66w ∨ p = 0xF2w) ∧ (op = 0x7Cw ∨ op = 0x7Dw ∨ op = 0xD0w) then
            let h = if op = 0x7Cw then VHadd else if op = 0x7Dw then VHsub else VAddSub in
              vex_rm (λd src. AvxInstr (VFpHorizontal vl (p = 0x66w) h d v src)) bits rest
          else if scalar ∧ op = 0x2Aw then
            vex_rm (λd src. AvxInstr (VCvtSI2Fp (p = 0xF2w) vex.w d v src)) bits rest
          else if scalar ∧ (op = 0x2Cw ∨ op = 0x2Dw) ∧ v = 0w then
            vex_rm (λd src. AvxInstr (VCvtFp2SI (p = 0xF2w) vex.w (op = 0x2Cw) d src)) bits rest
          else if scalar ∧ op = 0x5Aw then
            vex_rm (λd src. AvxInstr (VFpConvertScalar (p = 0xF3w) d v src)) bits rest
          else if v ≠ 0w then Rejected
          else if op = 0x5Aw then
            vex_rm (λd src. AvxInstr (VFpConvert vl (if p = 0w then VCvtPS2PD else VCvtPD2PS) d src)) bits rest
          else if op = 0x5Bw ∧ p ≠ 0xF2w then
            vex_rm (λd src. AvxInstr (VFpConvert vl (if p = 0w then VCvtDQ2PS
                                  else if p = 0x66w then VCvtPS2DQ else VCvtTPS2DQ) d src)) bits rest
          else if op = 0xE6w ∧ p ≠ 0w then
            vex_rm (λd src. AvxInstr (VFpConvert vl (if p = 0xF3w then VCvtDQ2PD
                                  else if p = 0x66w then VCvtTPD2DQ else VCvtPD2DQ) d src)) bits rest
          else if op = 0xAEw ∧ p = 0w ∧ ¬vex.l then decode_vex_mxcsr bits rest
          else Rejected
End

Definition decode_vex_fma_def:
  decode_vex_fma vex bits op rest =
    let order = (7 >< 4) op : word4; kind = (3 >< 1) op : word3 in
    if vex.pp ≠ 1w ∨ order <₊ 9w ∨ 11w <₊ order ∨ kind <₊ 3w then Rejected
    else
      let form = if order = 9w then Fma132 else if order = 10w then Fma213 else Fma231 in
        if word_bit 0 op ∧ kind ≠ 3w then
          let arith = if kind = 4w then FmaScalarAdd
                      else if kind = 5w then FmaScalarSub
                      else if kind = 6w then FmaScalarNegAdd else FmaScalarNegSub
          in vex_rm (λd src. AvxInstr (VFmaScalar vex.w arith form d vex.vvvv src)) bits rest
        else
          let arith = if kind = 3w then (if word_bit 0 op then FmaSubAdd else FmaAddSub)
                      else if kind = 4w then FmaAdd else if kind = 5w then FmaSub
                      else if kind = 6w then FmaNegAdd else FmaNegSub
          in vex_rm (λd src. AvxInstr (VFmaPacked (vex_vl vex) vex.w arith form d vex.vvvv src)) bits rest
End

Definition decode_vex_fp_def:
  decode_vex_fp vex bits op rest =
    if vex.mmap = 1w then decode_vex_fp_0f vex bits op rest
    else if vex.pp ≠ 1w then Rejected
    else if vex.mmap = 2w ∧ op = 0x13w ∧ ¬vex.w ∧ vex.vvvv = 0w then
      vex_rm (λd src. AvxInstr (VCvtPH2PS (vex_vl vex) d src)) bits rest
    else if vex.mmap = 2w then decode_vex_fma vex bits op rest
    else if vex.mmap ≠ 3w then Rejected
    else if op = 0x1Dw ∧ ¬vex.w ∧ vex.vvvv = 0w then
      vex_imm (λd src imm8. AvxInstr (VCvtPS2PH (vex_vl vex) d src imm8)) bits rest
    else if 0x08w ≤₊ op ∧ op ≤₊ 0x0Bw then
      let scalar = word_bit 1 op; wide = word_bit 0 op;
          fmt = vex_fp_format (vex_vl vex)
                  (if scalar then (if wide then 0xF2w else 0xF3w)
                   else if wide then 0x66w else 0w)
      in if ¬scalar ∧ vex.vvvv ≠ 0w then Rejected
         else vex_imm (λd src imm8. AvxInstr (VFpRound fmt d vex.vvvv src imm8)) bits rest
    else if op = 0x40w ∨ op = 0x41w ∧ ¬vex.l then
      let fmt = if op = 0x41w then VDotPd128 else if vex.l then VDotPs256 else VDotPs128 in
        vex_imm (λd src imm8. AvxInstr (VFpDot fmt d vex.vvvv src imm8)) bits rest
    else Rejected
End

Datatype:
  k_row = KBinaryRow k_binary | KNotRow | KTestRow bool | KShiftRow bool | KMoveRow word8
End

Definition opmask_rows_def:
  opmask_rows vex : (word8 # k_row) list =
    if vex.mmap = 1w then
      if vex.l then
        if word_bit 3 vex.vvvv ∨ 1w <₊ vex.pp then []
        else [(0x41w,KBinaryRow KAnd); (0x42w,KBinaryRow KAndN); (0x45w,KBinaryRow KOr);
              (0x46w,KBinaryRow KXnor); (0x47w,KBinaryRow KXor); (0x4Aw,KBinaryRow KAdd)] ++
             (if vex.w ∧ vex.pp = 1w then [] else [(0x4Bw,KBinaryRow KUnpack)])
      else if vex.vvvv ≠ 0w then []
      else (if vex.pp <₊ 2w then
              [(0x44w,KNotRow); (0x98w,KTestRow T); (0x99w,KTestRow F);
               (0x90w,KMoveRow 0w); (0x91w,KMoveRow 1w)]
            else []) ++
           (if vex.pp = 3w ∨ ¬vex.w ∧ vex.pp <₊ 2w then
              [(0x92w,KMoveRow 2w); (0x93w,KMoveRow 3w)]
            else [])
    else if vex.mmap = 3w ∧ ¬vex.l ∧ vex.vvvv = 0w ∧ vex.pp = 1w then
      [(0x30w,KShiftRow F); (0x31w,KShiftRow F); (0x32w,KShiftRow T); (0x33w,KShiftRow T)]
    else []
End

Definition opmask_size_def:
  opmask_size vex =
    if vex.w then (if vex.pp = 0w then S64 else S32)
    else if vex.pp = 0w then S16 else S8
End

Definition decode_kmove_def:
  decode_kmove vex bits op bytes =
    let sz = if vex.pp = 3w then (if vex.w then S64 else S32) else opmask_size vex in
      case (if (op:word8) <₊ 2w then decode_modrm bits bytes
            else decode_reg_modrm bits bytes) of
        Decoded (r,src) n =>
          (case src of
             RmMem a =>
               if vex.r then Rejected
               else Decoded (Avx512Instr (if op = 0w then KLoad sz (w2w r) src
                                          else KStore sz src (w2w r))) n
           | RmReg m =>
               if op = 0w ∧ ¬vex.r then Decoded (Avx512Instr (KMove sz (w2w r) (w2w m))) n
               else if op = 2w ∧ ¬vex.r then Decoded (Avx512Instr (KLoad sz (w2w r) src)) n
               else if op = 3w then Decoded (Avx512Instr (KStore sz (RmReg r) (w2w m))) n
               else Rejected
           | RmHigh _ => Rejected)
      | other => unmatched other
End

Definition decode_opmask_def:
  decode_opmask vex bits (op:word8) row bytes =
    case row of
      KMoveRow dir => decode_kmove vex bits dir bytes
    | _ =>
        (* VEX.B is ignored when ModRM.r/m names a k register. *)
        if vex.r then Rejected
        else
          case decode_reg_modrm bits bytes of
            Decoded (r,RmReg m) n =>
              (let d = w2w r : word3; v = w2w vex.vvvv : word3;
                   k = w2w m : word3; sz = opmask_size vex
               in case row of
                    KBinaryRow bin =>
                      (let width = if bin ≠ KUnpack then sz
                                   else if vex.w then S64 else if vex.pp = 0w then S32 else S16 in
                         Decoded (Avx512Instr (KBinary bin width d v k)) n)
                  | KNotRow => Decoded (Avx512Instr (KNot sz d k)) n
                  | KTestRow or_test => Decoded (Avx512Instr (KTest or_test sz d k)) n
                  | KShiftRow left =>
                      (case DROP n bytes of
                         [] => Truncated
                       | imm::_ =>
                           let width = if word_bit 0 op then (if vex.w then S64 else S32)
                                       else if vex.w then S16 else S8 in
                             Decoded (Avx512Instr (KShift left width d k imm)) (n + 1))
                  | KMoveRow _ => Rejected)
          | other => unmatched other
End

Definition decode_vex_op_def:
  decode_vex_op pf vex op rest =
    let bits = (vex.r, vex.x, vex.b, pf.addr32, pf.seg) in
      if vex.mmap = 1w ∧ op = 0x77w ∧ vex.pp = 0w ∧ vex.vvvv = 0w then
        Decoded (if vex.l then (AvxInstr Vzeroall) else (AvxInstr Vzeroupper)) 0
      else if vex.mmap = 1w ∧ op = 0xF7w ∧ vex.pp = 1w ∧ ¬vex.l ∧ vex.vvvv = 0w then
        (case decode_reg_modrm bits rest of
           Decoded (x, RmReg m) n =>
             Decoded (AvxInstr (VMaskmovdqu (memory_address pf.addr32 pf.seg (Mem (SOME 7w) NONE 0w 0w)) x m)) n
         | other => unmatched other)
      else if vex.mmap = 2w ∧ vex.pp = 1w ∧ (7 >< 2) op = (0x24w:word6) then
        (case decode_vsib bits vex.vvvv rest of
           Decoded (dst, addr) n =>
             Decoded (AvxInstr (VGather (vex_gather_shape vex.l (word_bit 0 op) vex.w) dst addr vex.vvvv)) n
         | other => unmatched other)
      else
        case decode_vex_packed vex bits op rest of
          Rejected =>
            (case decode_vex_moves vex bits op rest of
               Rejected =>
                 (case decode_vex_lanes vex bits op rest of
                    Rejected =>
                      (case decode_vex_fp vex bits op rest of
                         Rejected =>
                           (case ALOOKUP (opmask_rows vex) op of
                              SOME row => decode_opmask vex bits op row rest
                            | NONE => decode_vex_bmi vex bits op rest)
                       | res => res)
                  | res => res)
             | res => res)
        | res => res
End

Definition decode_vex_def:
  decode_vex pf short bytes =
    case decode_vex_prefix short bytes of
      Decoded vex p =>
        (case DROP (p - 1) bytes of
           [] => Truncated
         | op::rest =>
             case decode_vex_op pf vex op rest of
               Decoded i n => Decoded i (p + 1 + n)
             | other => unmatched other)
    | other => unmatched other
End

Definition decode_x87_arith_def:
  decode_x87_arith stack_dest (d:word3) =
    if d = 0w then SOME F80Add
    else if d = 1w then SOME F80Mul
    else if d = 4w then SOME (if stack_dest then F80SubR else F80Sub)
    else if d = 5w then SOME (if stack_dest then F80Sub else F80SubR)
    else if d = 6w then SOME (if stack_dest then F80DivR else F80Div)
    else if d = 7w then SOME (if stack_dest then F80Div else F80DivR)
    else NONE
End

Definition decode_x87_reg_def:
  decode_x87_reg op (m:word8) =
    let d = (5 >< 3) m : word3; r = (2 >< 0) m : word3 in
      if (op = 0xD8w ∨ op = 0xDCw) ∧ (d = 2w ∨ d = 3w) ∨ op = 0xDEw ∧ d = 2w then
        SOME (X87Instr (X87Compare F F (if d = 3w ∨ op = 0xDEw then 1 else 0) r))
      else if op = 0xDEw ∧ m = 0xD9w then SOME (X87Instr (X87Compare F F 2 1w))
      else if op = 0xDAw ∧ m = 0xE9w then SOME (X87Instr (X87Compare T F 2 1w))
      else if (op = 0xDBw ∨ op = 0xDFw) ∧ (d = 5w ∨ d = 6w) then
        SOME (X87Instr (X87Compare (d = 5w) T (if op = 0xDFw then 1 else 0) r))
      else if (op = 0xDAw ∨ op = 0xDBw) ∧ d <₊ 4w then
        let cc = if d = 3w then 10w else 2w + 2w * w2w d in
          SOME (X87Instr (X87Cmov (cc + if op = 0xDBw then 1w else 0w) r))
      else if op = 0xD8w ∨ op = 0xDCw ∨ op = 0xDEw then
        let dst = (op ≠ 0xD8w);
            form = if ¬dst then X87ToTop else if op = 0xDCw then X87ToStack else X87ToStackPop
        in OPTION_MAP (λarith. X87Instr (X87Arith arith form r)) (decode_x87_arith dst d)
      else if op = 0xD9w then
        if m = 0xFAw then SOME (X87Instr X87Sqrt)
        else if d = 0w then SOME (X87Instr (X87LoadStack r))
        else if d = 1w then SOME (X87Instr (X87Exchange r))
        else if m = 0xD0w then SOME (X87Instr (X87Control X87Nop))
        else if d = 3w then SOME (X87Instr (X87StoreStack X87CopyPopNoCheck r))
        else if m = 0xF6w then SOME (X87Instr (X87Control X87DecTop))
        else if m = 0xF7w then SOME (X87Instr (X87Control X87IncTop))
        else if m = 0xE0w then SOME (X87Instr (X87Sign T))
        else if m = 0xE1w then SOME (X87Instr (X87Sign F))
        else if m = 0xE4w then SOME (X87Instr X87Test)
        else if m = 0xE5w then SOME (X87Instr X87Examine)
        else if m = 0xE8w then SOME (X87Instr (X87LoadConst X87One))
        else if m = 0xE9w then SOME (X87Instr (X87LoadConst X87L2T))
        else if m = 0xEAw then SOME (X87Instr (X87LoadConst X87L2E))
        else if m = 0xEBw then SOME (X87Instr (X87LoadConst X87Pi))
        else if m = 0xECw then SOME (X87Instr (X87LoadConst X87Lg2))
        else if m = 0xEDw then SOME (X87Instr (X87LoadConst X87Ln2))
        else if m = 0xEEw then SOME (X87Instr (X87LoadConst X87Zero))
        else if m = 0xF0w then SOME (X87Instr (X87Trans X87Exp2m1))
        else if m = 0xF1w then SOME (X87Instr (X87Trans X87Log2))
        else if m = 0xF2w then SOME (X87Instr (X87Trans X87Tan))
        else if m = 0xF3w then SOME (X87Instr (X87Trans X87Atan))
        else if m = 0xF4w then SOME (X87Instr X87Extract)
        else if m = 0xF5w then SOME (X87Instr (X87Remainder T))
        else if m = 0xF8w then SOME (X87Instr (X87Remainder F))
        else if m = 0xF9w then SOME (X87Instr (X87Trans X87Log2p1))
        else if m = 0xFBw then SOME (X87Instr (X87Trans X87SinCos))
        else if m = 0xFCw then SOME (X87Instr X87Round)
        else if m = 0xFDw then SOME (X87Instr X87Scale)
        else if m = 0xFEw then SOME (X87Instr (X87Trans X87Sin))
        else if m = 0xFFw then SOME (X87Instr (X87Trans X87Cos))
        else NONE
      else if op = 0xDBw then
        if m = 0xE0w then SOME (X87Instr (X87Control X87EnableInterrupts))
        else if m = 0xE1w then SOME (X87Instr (X87Control X87DisableInterrupts))
        else if m = 0xE2w then SOME (X87Instr (X87Control X87Clear))
        else if m = 0xE3w then SOME (X87Instr (X87Control X87Init))
        else if m = 0xE4w then SOME (X87Instr (X87Control X87SetProtectedMode))
        else NONE
      else if op = 0xDDw ∨ op = 0xDFw then
        if d = 0w then SOME (X87Instr (X87Free (op = 0xDFw) r))
        else if d = 1w then SOME (X87Instr (X87Exchange r))
        else if d = 2w ∧ op = 0xDDw then SOME (X87Instr (X87StoreStack X87Copy r))
        else if d = 2w ∨ d = 3w then SOME (X87Instr (X87StoreStack X87CopyPop r))
        else if op = 0xDDw ∧ (d = 4w ∨ d = 5w) then
          SOME (X87Instr (X87Compare T F (if d = 5w then 1 else 0) r))
        else if op = 0xDFw ∧ m = 0xE0w then SOME (X87Instr (X87StoreSW (RmReg 0w)))
        else NONE
      else NONE
End

Definition decode_x87_mem_def:
  decode_x87_mem short op (d:word3) a =
    if op = 0xD8w ∨ op = 0xDCw then
      if d = 2w ∨ d = 3w then SOME (X87Instr (X87CompareMem (op = 0xDCw) (d = 3w) a))
      else OPTION_MAP (λarith. X87Instr (X87ArithMem arith (op = 0xDCw) a)) (decode_x87_arith F d)
    else if op = 0xDAw ∨ op = 0xDEw then
      let sz = if op = 0xDAw then S32 else S16 in
        if d = 2w ∨ d = 3w then SOME (X87Instr (X87CompareInt sz (d = 3w) a))
        else OPTION_MAP (λarith. X87Instr (X87ArithInt arith sz a)) (decode_x87_arith F d)
    else if op = 0xD9w ∨ op = 0xDDw then
      let dbl = (op = 0xDDw) in
        if d = 0w then SOME (X87Instr (X87LoadFloat dbl a))
        else if dbl ∧ d = 1w then SOME (X87Instr (X87StoreInt X87IntTruncate S64 a))
        else if d = 2w ∨ d = 3w then SOME (X87Instr (X87StoreFloat dbl (d = 3w) a))
        else if d = 4w then SOME (X87Instr (X87RestoreEnv short dbl a))
        else if ¬dbl ∧ d = 5w then SOME (X87Instr (X87LoadCW a))
        else if d = 6w then SOME (X87Instr (X87SaveEnv short dbl a))
        else if d = 7w then SOME (if dbl then (X87Instr (X87StoreSW (RmMem a))) else (X87Instr (X87StoreCW a)))
        else NONE
    else if op = 0xDBw ∨ op = 0xDFw then
      let sz = if op = 0xDBw then S32 else S16 in
        if d = 0w then SOME (X87Instr (X87LoadInt sz a))
        else if d = 1w then SOME (X87Instr (X87StoreInt X87IntTruncate sz a))
        else if d = 2w then SOME (X87Instr (X87StoreInt X87IntStore sz a))
        else if d = 3w then SOME (X87Instr (X87StoreInt X87IntPop sz a))
        else if op = 0xDFw ∧ d = 4w then SOME (X87Instr (X87LoadBCD a))
        else if d = 5w then SOME (if op = 0xDBw then (X87Instr (X87Load80 a)) else (X87Instr (X87LoadInt S64 a)))
        else if op = 0xDFw ∧ d = 6w then SOME (X87Instr (X87StoreBCD a))
        else if d = 7w then SOME (if op = 0xDBw then (X87Instr (X87Store80 a)) else (X87Instr (X87StoreInt X87IntPop S64 a)))
        else NONE
    else NONE
End

Definition decode_x87_def:
  decode_x87 bits short op [] = Truncated ∧
  decode_x87 bits short op (m::rest) =
    if (7 >< 6) m = (3w:word2) then
      (case decode_x87_reg op m of
         SOME i => Decoded i 2
       | NONE => Rejected)
    else
      case decode_modrm bits (m::rest) of
        Decoded (_, RmMem a) n =>
          (case decode_x87_mem short op ((5 >< 3) m) a of
             SOME i => Decoded i (1 + n)
           | NONE => Rejected)
      | other => unmatched other
End

Datatype:
  evex_row = EvexIntegerAdd bool | EvexFloatAdd bool | EvexMoveRow bool bool
End

Definition evex_0f_rows_def:
  evex_0f_rows (p1:word8) : (word8 # evex_row) list =
    let pp = (1 >< 0) p1 : word2;
        w = word_bit 7 p1;
        adds = if pp = 1w then
                 if w then [(0xD4w, EvexIntegerAdd T); (0x58w, EvexFloatAdd T)]
                 else [(0xFEw, EvexIntegerAdd F)]
               else if pp = 0w ∧ ¬w then [(0x58w, EvexFloatAdd F)]
               else [];
        moves = if ¬w ∧ (pp = 1w ∨ pp = 2w) ∧ (6 >< 3) p1 = (15w:word4) then
                  [(0x6Fw, EvexMoveRow (pp = 1w) F); (0x7Fw, EvexMoveRow (pp = 1w) T)]
                else []
    in adds ++ moves
End

Definition evex_row_p2_ok_def:
  evex_row_p2_ok (p2:word8) row =
    let l = (6 >< 5) p2 : word2;
        b = word_bit 4 p2
    in case row of
         EvexIntegerAdd _ => l ≠ 3w
       | EvexFloatAdd _ => l ≠ 3w ∨ b
       | EvexMoveRow _ _ => l ≠ 3w ∧ ¬b ∧ word_bit 3 p2
End

Definition evex_width_def:
  evex_width (l:word2) =
    if l = 0w then SOME Evex128
    else if l = 1w then SOME Evex256
    else if l = 2w then SOME Evex512
    else NONE
End

Definition evex_bytes_def:
  evex_bytes Evex128 = 16n ∧
  evex_bytes Evex256 = 32n ∧
  evex_bytes Evex512 = 64n
End

Definition evex_element_bytes_def:
  evex_element_bytes wide = if wide then 8n else 4n
End

Definition evex_reg_def:
  evex_reg high (r:word4) : word5 = (if high then 16w else 0w) + w2w r
End

Definition evex_scale_disp_def:
  evex_scale_disp k (Mem b i sc d) = Mem b i sc (n2w k * d) ∧
  evex_scale_disp k (RipRel d) = RipRel (n2w k * d) ∧
  evex_scale_disp k (Addr32 a) = Addr32 (evex_scale_disp k a) ∧
  evex_scale_disp k (Segment sr a) = Segment sr (evex_scale_disp k a)
End

Definition decode_evex_modrm_def:
  decode_evex_modrm pf p0 n broadcast [] = Truncated ∧
  decode_evex_modrm pf (p0:word8) n broadcast (m::rest) =
    case decode_modrm (¬word_bit 7 p0, ¬word_bit 6 p0, ¬word_bit 5 p0,
                       pf.addr32, pf.seg) (m::rest) of
      Decoded (r,rm) len =>
        let dest = evex_reg (¬word_bit 4 p0) r in
        (case rm of
           RmReg src => Decoded (dest, EvexReg (evex_reg (¬word_bit 6 p0) src)) len
         | RmHigh _ => Rejected
         | RmMem a =>
             let a = if ((7 >< 6) m : word2) = 1w then evex_scale_disp n a else a
             in Decoded (dest, if broadcast then EvexBroadcast a else EvexMem a) len)
    | other => unmatched other
End

Definition decode_evex_operands_def:
  decode_evex_operands pf p0 (p1:word8) (p2:word8) row bytes =
    let k = (2 >< 0) p2 : word3;
        z = word_bit 7 p2;
        pred = if k = 0w then EvexUnmasked else if z then EvexZero k else EvexMerge k;
        l = (6 >< 5) p2 : word2;
        b = word_bit 4 p2;
        v = evex_reg (¬word_bit 3 p2) (¬((6 >< 3) p1))
    in
      case row of
        EvexMoveRow aligned store =>
          (case evex_width l of
             NONE => Rejected
           | SOME w =>
               if store ∧ z ∧
                  (case bytes of [] => F | m::_ => (7 >< 6) m ≠ (3w:word2))
               then Rejected
               else
                 case decode_evex_modrm pf p0 (evex_bytes w) F bytes of
                   Decoded (d,src) n =>
                     (case src of
                        EvexReg r =>
                          Decoded (EvexMove w aligned pred (if store then r else d)
                                     (EvexReg (if store then d else r))) n
                      | EvexMem a =>
                          Decoded (if store then EvexStore w aligned pred a d
                                   else EvexMove w aligned pred d src) n
                      | EvexBroadcast _ => Rejected)
                 | other => unmatched other)
      | _ =>
          let (fp,wide) = case row of
                            EvexIntegerAdd q => (F,q)
                          | EvexFloatAdd pd => (T,pd)
                          | EvexMoveRow _ _ => (F,F)
          in
            case bytes of
              [] => Truncated
            | m::_ =>
              if b ∧ (7 >< 6) m = (3w:word2) then
                if ¬fp then Rejected
                else
                  (case decode_evex_modrm pf p0 64 F bytes of
                     Decoded (d,EvexReg r) n => Decoded (EvexAddER wide pred d v r l) n
                   | other => unmatched other)
              else
                (case evex_width l of
                   NONE => Rejected
                 | SOME w =>
                     let n = if b then evex_element_bytes wide else evex_bytes w in
                     case decode_evex_modrm pf p0 n b bytes of
                       Decoded (d,src) n =>
                         Decoded (if fp then EvexAddF w wide pred d v src
                                  else EvexAddI w wide pred d v src) n
                     | other => unmatched other)
End

Definition decode_evex_def:
  decode_evex pf [] = Truncated ∧
  decode_evex pf (p0::rest) =
    (* APX extensions of the GPR fields are outside the AVX-512 map. *)
    if p0 && 0x0Fw ≠ 1w then Rejected
    else case rest of
      [] => Truncated
    | p1::rest =>
        let rows = evex_0f_rows p1 in
          if ¬word_bit 2 p1 ∨ NULL rows then Rejected
          else case rest of
            [] => Truncated
          | p2::rest =>
              if word_bit 7 p2 ∧ (2 >< 0) p2 = (0w:word3) then Rejected
              else case rest of
                [] => if EXISTS (λ(_,row). evex_row_p2_ok p2 row) rows then Truncated else Rejected
              | op::rest =>
                  case ALOOKUP rows op of
                    NONE => Rejected
                  | SOME row =>
                      if ¬evex_row_p2_ok p2 row then Rejected
                      else case decode_evex_operands pf p0 p1 p2 row rest of
                        Decoded i n => Decoded (Avx512Instr i) (5 + n)
                      | other => unmatched other
End

(* The instruction after the prefixes, from its opcode byte op on, with the
   number of bytes from op on. A 66 prefix before a near branch is rejected:
   Intel and AMD CPUs execute it differently. *)
Definition decode_one_def:
  decode_one pf (op:word8) rest =
    let rex = pf.rex; bits = modrm_bits pf; sz = op_size pf; ssz = stack_size pf;
        bsz = if word_bit 0 op then sz else S8;
        rb = reg_num (word_bit 0 rex) (w2w op)
    in
      if op <₊ 0x40w ∧ (op && 7w) <₊ 4w then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n =>
             let r = sized bsz rex (RmReg reg); m = sized bsz rex rm in
               Decoded (if word_bit 1 op then Binop (alu (w2w (op >>> 3))) bsz r m
                        else Binop (alu (w2w (op >>> 3))) bsz m r) (1 + n)
         | other => unmatched other)
      else if op <₊ 0x40w ∧ (op && 6w) = 4w then
        (case immediate (imm_bytes bsz) rest of
           Decoded v n => Decoded (BinopImm (alu (w2w (op >>> 3))) bsz (RmReg 0w) v) (1 + n)
         | other => unmatched other)
      else if op && 0xF8w = 0x50w then Decoded (Push ssz (RmReg rb)) 1
      else if op && 0xF8w = 0x58w then Decoded (Pop ssz (RmReg rb)) 1
      else if op = 0x63w then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n => Decoded (Movx T sz (if sz = S64 then S32 else sz) reg rm) (1 + n)
         | other => unmatched other)
      else if op = 0x68w ∨ op = 0x6Aw then
        (case immediate (if op = 0x6Aw then 1 else imm_bytes ssz) rest of
           Decoded v n => Decoded (PushImm ssz v) (1 + n)
         | other => unmatched other)
      else if op = 0x69w ∨ op = 0x6Bw then
        (case modrm_imm bits (if op = 0x6Bw then 1 else imm_bytes sz) rest of
           Decoded (reg, rm, v) n => Decoded (Imul sz reg rm (SOME v)) (1 + n)
         | other => unmatched other)
      else if op && 0xF0w = 0x70w then
        (if pf.opsize then Rejected
         else case immediate 1 rest of
                Decoded d n => Decoded (Jcc (w2w op) d) (1 + n)
              | other => unmatched other)
      else if op = 0x80w ∨ op = 0x81w ∨ op = 0x83w then
        (case modrm_imm bits (if op = 0x81w then imm_bytes sz else 1) rest of
           Decoded (reg, rm, v) n =>
             let s = if op = 0x80w then S8 else sz in
               Decoded (BinopImm (alu (w2w reg)) s (sized s rex rm) v) (1 + n)
         | other => unmatched other)
      else if 0x84w ≤₊ op ∧ op ≤₊ 0x8Bw then
        (case modrm_imm bits 0 rest of
           Decoded (reg, rm, _) n =>
             let r = sized bsz rex (RmReg reg); m = sized bsz rex rm in
               Decoded (if op <₊ 0x86w then Binop TEST bsz m r
                        else if op <₊ 0x88w then Xchg bsz m r
                        else if word_bit 1 op then Mov bsz r m
                        else Mov bsz m r) (1 + n)
         | other => unmatched other)
      else if op = 0x8Dw then
        (case decode_modrm (modrm_bits (pf with seg := NONE)) rest of
           Decoded (reg, RmMem a) n => Decoded (Lea sz reg a) (1 + n)
         | other => unmatched other)
      else if op = 0x8Fw then
        (case reg_field rest of
           NONE => Truncated
         | SOME d =>
             if d ≠ 0w then Rejected
             else case modrm_imm bits 0 rest of
                    Decoded (_, rm, _) n => Decoded (Pop ssz rm) (1 + n)
                  | other => unmatched other)
      else if op && 0xF8w = 0x90w then
        (if op = 0x90w ∧ ¬word_bit 0 rex then Decoded Nop 1
         else if op = 0x90w ∧ pf.rep = 0xF3w then Decoded (PauseRexB sz) 1
         else Decoded (Xchg sz (RmReg rb) (RmReg 0w)) 1)
      else if op = 0x98w then Decoded (Cbw sz) 1
      else if op = 0x99w then Decoded (Cwd sz) 1
      else if op = 0x9Bw then Decoded (X87Instr (X87Control X87Wait)) 1
      else if op = 0x9Cw then Decoded (Pushf ssz) 1
      else if op = 0x9Dw then Decoded (Popf ssz) 1
      else if op = 0x9Ew then Decoded Sahf 1
      else if op = 0x9Fw then Decoded Lahf 1
      else if op && 0xFCw = 0xA0w then
        (case immediate (if pf.addr32 then 4 else 8) rest of
           Decoded a n =>
             let m = RmMem (memory_address pf.addr32 pf.seg (Mem NONE NONE 0w a)) in
               Decoded (if word_bit 1 op then Mov bsz m (RmReg 0w) else Mov bsz (RmReg 0w) m)
                       (1 + n)
         | other => unmatched other)
      else if op = 0xA8w ∨ op = 0xA9w then
        (case immediate (imm_bytes bsz) rest of
           Decoded v n => Decoded (BinopImm TEST bsz (RmReg 0w) v) (1 + n)
         | other => unmatched other)
      else if 0xA4w ≤₊ op ∧ op ≤₊ 0xAFw then
        let sop = string_op op in
          Decoded (StringOp sop bsz (string_rep op pf.rep) pf.addr32
                     (if sop = STOS ∨ sop = SCAS then NONE else pf.seg)) 1
      else if op && 0xF0w = 0xB0w then
        (let s = if op <₊ 0xB8w then S8 else sz in
           case immediate (if s = S64 then 8 else imm_bytes s) rest of
             Decoded v n => Decoded (MovImm s (sized s rex (RmReg rb)) v) (1 + n)
           | other => unmatched other)
      else if op = 0xC0w ∨ op = 0xC1w ∨ op && 0xFCw = 0xD0w then
        (case reg_field rest of
           NONE => Truncated
         | SOME d =>
             if d = 6w then Rejected
             else case modrm_imm bits (if op <₊ 0xD0w then 1 else 0) rest of
                    Decoded (_, rm, v) n =>
                      let count = if op <₊ 0xD0w then SOME (w2w v)
                                  else if op <₊ 0xD2w then SOME 1w else NONE;
                          m = sized bsz rex rm
                      in
                        Decoded (if d = 4w then Shift SHL bsz m count
                                 else if d = 5w then Shift SHR bsz m count
                                 else if d = 7w then Shift SAR bsz m count
                                 else Rotate (rotate_op d) bsz m count) (1 + n)
                  | other => unmatched other)
      else if op = 0xC2w ∨ op = 0xC3w then
        (if pf.opsize then Rejected
         else if op = 0xC3w then Decoded (Ret 0w) 1
         else case immediate 2 rest of
                Decoded v n => Decoded (Ret (w2w v)) (1 + n)
              | other => unmatched other)
      else if op = 0xC6w ∨ op = 0xC7w then
        (case reg_field rest of
           NONE => Truncated
         | SOME d =>
             if d ≠ 0w then Rejected
             else case modrm_imm bits (imm_bytes bsz) rest of
                    Decoded (_, rm, v) n => Decoded (MovImm bsz (sized bsz rex rm) v) (1 + n)
                  | other => unmatched other)
      else if op = 0xC8w then
        (case rest of
           a::b::c::_ => Decoded (Enter ssz (w2w (le_word [a; b])) c) 4
         | _ => Truncated)
      else if op = 0xC9w then Decoded (Leave ssz) 1
      else if op = 0xD7w then Decoded (Xlat pf.addr32 pf.seg) 1
      else if op && 0xF8w = 0xD8w then decode_x87 bits (sz = S16) op rest
      else if op && 0xFCw = 0xE0w then
        (if pf.opsize then Rejected
         else case immediate 1 rest of
                Decoded d n =>
                  Decoded (Loop pf.addr32 (if op = 0xE0w then LOOPNE else if op = 0xE1w then LOOPE
                                           else if op = 0xE2w then LOOP else JRCXZ) d) (1 + n)
              | other => unmatched other)
      else if op = 0xE8w ∨ op = 0xE9w ∨ op = 0xEBw then
        (if pf.opsize then Rejected
         else case immediate (if op = 0xEBw then 1 else 4) rest of
                Decoded d n => Decoded (if op = 0xE8w then Call d else Jmp d) (1 + n)
              | other => unmatched other)
      else if op = 0xF5w then Decoded (FlagOp CMC) 1
      else if op = 0xF8w then Decoded (FlagOp CLC) 1
      else if op = 0xF9w then Decoded (FlagOp STC) 1
      else if op = 0xFCw then Decoded (FlagOp CLD) 1
      else if op = 0xFDw then Decoded (FlagOp STD) 1
      else if op = 0xF6w ∨ op = 0xF7w then
        (case reg_field rest of
           NONE => Truncated
         | SOME d =>
             if d = 1w then Rejected
             else case modrm_imm bits (if d = 0w then imm_bytes bsz else 0) rest of
                    Decoded (_, rm, v) n =>
                      let m = sized bsz rex rm in
                        Decoded (if d = 0w then BinopImm TEST bsz m v
                                 else if d = 2w then Not bsz m
                                 else if d = 3w then Neg bsz m
                                 else if d = 4w then MulWide F bsz m
                                 else if d = 5w then MulWide T bsz m
                                 else if d = 6w then Div F bsz m
                                 else Div T bsz m) (1 + n)
                  | other => unmatched other)
      else if op = 0xFEw ∨ op = 0xFFw then
        (case reg_field rest of
           NONE => Truncated
         | SOME d =>
             if op = 0xFEw ∧ 2w ≤₊ d ∨ d = 3w ∨ d = 5w ∨ d = 7w ∨
                pf.opsize ∧ (d = 2w ∨ d = 4w) then Rejected
             else case modrm_imm bits 0 rest of
                    Decoded (_, rm, _) n =>
                      let m = sized bsz rex rm in
                        Decoded (if d = 0w then Inc bsz m
                                 else if d = 1w then Dec bsz m
                                 else if d = 2w then CallInd rm
                                 else if d = 4w then JmpInd rm
                                 else Push ssz rm) (1 + n)
                  | other => unmatched other)
      else if op = 0x0Fw then decode_0f pf rest
      else if op = 0xC4w ∨ op = 0xC5w then
        (if pf.opsize ∨ pf.rep ≠ 0w ∨ rex ≠ 0w then Rejected
         else decode_vex pf (op = 0xC5w) rest)
      else if op = 0x62w then
        (if pf.opsize ∨ pf.rep ≠ 0w ∨ rex ≠ 0w then Rejected
         else decode_evex pf rest)
      else Rejected
End

(* LOCK has the same effect as the unlocked instruction in a single thread. *)
Definition lockable_def:
  lockable i =
    case i of
      Binop op _ (RmMem _) _ => op ≠ CMP ∧ op ≠ TEST
    | BinopImm op _ (RmMem _) _ => op ≠ CMP ∧ op ≠ TEST
    | Not _ (RmMem _) => T
    | Neg _ (RmMem _) => T
    | Inc _ (RmMem _) => T
    | Dec _ (RmMem _) => T
    | Xchg _ (RmMem _) _ => T
    | Xadd _ (RmMem _) _ => T
    | Cmpxchg _ (RmMem _) _ => T
    | Cmpxchg2 _ _ => T
    | Bt op _ (RmMem _) _ => op ≠ BT
    | BtImm op _ (RmMem _) _ => op ≠ BT
    | _ => F
End

(* An instruction and its length in bytes, at most 15: prefixes, at most one
   of F2 and F3, then the opcode; a REX byte counts only as the last prefix.
   A VEX or EVEX form after any REX byte is rejected, as QEMU does, rather than
   reading a REX byte before other prefixes as ignored, as XED does. *)
Definition decode_def:
  decode bytes =
    let (prefixes, body) = split_prefixes bytes;
        p = LENGTH prefixes;
        locked = has_prefix 0xF0w prefixes
    in
      if has_prefix 0xF2w prefixes ∧ has_prefix 0xF3w prefixes ∨
         has_rex prefixes ∧ (case body of b::_ => b = 0xC4w ∨ b = 0xC5w ∨ b = 0x62w | [] => F) then Rejected
      else
        let rev = REVERSE prefixes;
            rex = (case rev of
                     b::_ => if b && 0xF0w = 0x40w then b else 0w
                   | [] => 0w);
            pf = <| opsize := has_prefix 0x66w prefixes; addr32 := has_prefix 0x67w prefixes;
                    rep := (if has_prefix 0xF3w prefixes then 0xF3w
                            else if has_prefix 0xF2w prefixes then 0xF2w else 0w);
                    rex := rex; seg := last_segment rev |>
        in
          case body of
            [] => Truncated
          | op::more =>
              if locked ∧ (op = 0xC4w ∨ op = 0xC5w ∨ op = 0x62w) then Rejected
              else case decode_one pf op more of
                Decoded i n =>
                  if p + n ≤ 15 ∧ (¬locked ∨ lockable i) then
                    Decoded i (p + n)
                  else Rejected
              | other => other
End

(* Semantics *)

Definition read_reg_def:
  read_reg ops s r = ops.get_reg s.regs r
End

Definition write_reg_def:
  write_reg ops r v s = s with regs := ops.put_reg r v s.regs
End

Definition read_xmm_def:
  read_xmm ops s x = ops.get_xmm s.xmm x
End

Definition write_xmm_def:
  write_xmm ops x v s = s with xmm := ops.put_xmm x v s.xmm
End

Definition x87_read_phys_def:
  x87_read_phys ops x r = ops.get_st x.st r
End

Definition x87_write_phys_def:
  x87_write_phys ops r v x =
    x with <| st := ops.put_st r v x.st;
              tags := x.tags || (1w << w2n r) |>
End

Definition read_ymmh_def:
  read_ymmh ops s x = ops.get_xmm s.ymmh x
End

Definition write_ymmh_def:
  write_ymmh ops x v s = s with ymmh := ops.put_xmm x v s.ymmh
End

(* ZMM0–15 share their low 256 bits with the XMM and YMM projections. *)
Definition read_zmm_def:
  read_zmm ops s (r:word5) : 512 word =
    if word_bit 4 r then ops.get_zmm16 s.zmm16 (w2w r)
    else ops.get_zmmh s.zmmh (w2w r) @@
           ((read_ymmh ops s (w2w r) @@ read_xmm ops s (w2w r)) : 256 word)
End

Definition write_zmm_def:
  write_zmm ops (r:word5) (v:512 word) s =
    let x = w2w r in
    if word_bit 4 r then s with zmm16 := ops.put_zmm16 x v s.zmm16
    else write_ymmh ops x ((255 >< 128) v)
           (write_xmm ops x (w2w v) (s with zmmh := ops.put_zmmh x ((511 >< 256) v) s.zmmh))
End

Definition read_opmask_def:
  read_opmask ops s r = ops.get_opmask s.opmask r
End

Definition write_opmask_def:
  write_opmask ops r v s = s with opmask := ops.put_opmask r v s.opmask
End

Theorem read_zmm_low:
  ((255 >< 0) (read_zmm ops s (w2w r)) : 256 word) =
    read_ymmh ops s r @@ read_xmm ops s r ∧
  ((127 >< 0) (read_zmm ops s (w2w r)) : word128) = read_xmm ops s r
Proof
  `¬word_bit 4 (w2w (r:word4) : word5)` by wordsLib.WORD_DECIDE_TAC >>
  simp[read_zmm_def, w2w_w2w] >>
  wordsLib.WORD_DECIDE_TAC
QED

Theorem read_zmm_after_write:
  read_zmm functional_storage (write_zmm functional_storage r v s) r = v
Proof
  Cases_on `word_bit 4 r` >>
  simp[read_zmm_def, write_zmm_def, read_xmm_def, write_xmm_def,
       read_ymmh_def, write_ymmh_def, functional_storage_def,
       combinTheory.APPLY_UPDATE_THM] >>
  wordsLib.WORD_DECIDE_TAC
QED

Definition write_vex_vec_def:
  write_vex_vec ops vl d lo hi s =
    (write_ymmh ops d (if vl = V128 then 0w else hi) (write_xmm ops d lo s))
      with zmmh := ops.put_zmmh d 0w s.zmmh
End

Definition zero_vec_regs_def:
  zero_vec_regs ops 0 xs = xs ∧
  zero_vec_regs ops (SUC n) xs = ops.put_xmm (n2w n) 0w (zero_vec_regs ops n xs)
End

(* Lane i of four 32-bit lanes, and the vector of four lanes, lane 0 lowest. *)
Definition lane32_def:
  lane32 (i:num) (v:word128) : word32 = w2w (v >>> (32 * i))
End

Definition lanes32_def:
  lanes32 (l0:word32) (l1:word32) (l2:word32) (l3:word32) : word128 =
    w2w l0 ‖ (w2w l1 << 32) ‖ (w2w l2 << 64) ‖ (w2w l3 << 96)
End

Theorem lane32_packed:
  (∀i. i < 4 ⇒
    lane32 i (lanes32 a b c d) = if i = 0 then a else if i = 1 then b else if i = 2 then c else d)
Proof
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >>
  simp[lane32_def, lanes32_def] >>
  rpt conj_tac >> blastLib.BBLAST_TAC
QED

Theorem lane32_low_widen:
  lane32 0 (w2w (x:word32)) = x
Proof
  simp[lane32_def] >> blastLib.BBLAST_TAC
QED

Definition paddd_def:
  paddd a b =
    lanes32 (lane32 0 a + lane32 0 b) (lane32 1 a + lane32 1 b)
            (lane32 2 a + lane32 2 b) (lane32 3 a + lane32 3 b)
End

(* Two 64-bit lane sums. *)
Definition paddq_def:
  paddq (a:word128) (b:word128) =
    (w2w (w2w a + w2w b : word64) : word128) ‖
    (w2w (w2w (a >>> 64) + w2w (b >>> 64) : word64) << 64)
End

(* The low n bytes of the PCMPEQB result: all ones where a and b agree. *)
Definition bytes_eq_def:
  bytes_eq 0 (a:word128) (b:word128) = 0w : word128 ∧
  bytes_eq (SUC n) a b =
    bytes_eq n a b ‖
    (if (w2w (a >>> (8 * n)) : word8) = w2w (b >>> (8 * n)) then 0xFFw << (8 * n) else 0w)
End

(* The sign bits of the low n w-bit lanes of v: MOVMSKPS and MOVMSKPD;
   PMOVMSKB has byte_signs. *)
Definition lane_signs_def:
  lane_signs w 0 (v:word128) = 0w : word64 ∧
  lane_signs w (SUC n) v = lane_signs w n v ‖ (if word_bit (w * n + w - 1) v then 1w << n else 0w)
End

(* Bit i is the top bit of byte i of v, for the low n bytes. *)
Definition byte_signs_def:
  byte_signs 0 (v:word128) = 0w : word64 ∧
  byte_signs (SUC n) v = byte_signs n v ‖ (if word_bit (8 * n + 7) v then 1w << n else 0w)
End

(* Lane i of two 64-bit lanes, and the vector of two lanes, lane 0 lowest. *)
Definition lane64_def:
  lane64 (i:num) (v:word128) : word64 = w2w (v >>> (64 * i))
End

Definition lanes64_def:
  lanes64 (l0:word64) (l1:word64) : word128 = w2w l0 ‖ (w2w l1 << 64)
End

Theorem lanes64_extract:
  lane64 0 (lanes64 lo hi) = lo ∧ lane64 1 (lanes64 lo hi) = hi
Proof
  simp[lane64_def, lanes64_def] >> blastLib.BBLAST_TAC
QED

Theorem word_bit_lane64:
  word_bit j (lane64 i v) ⇔ j < 64 ∧ word_bit (64 * i + j) v
Proof
  `j + 64 * i = 64 * i + j` by decide_tac >>
  Cases_on `j < 64`
  >- (`j < 128` by decide_tac >>
      asm_simp_tac bool_ss [lane64_def, word_bit_thm, dimindex_64, dimindex_128,
        w2w, word_lsr_def, fcpTheory.FCP_BETA]) >>
  simp[word_bit_thm, dimindex_64]
QED

Theorem word_bit_lanes64:
  word_bit j (lanes64 lo hi) ⇔
    if j < 64 then word_bit j lo else word_bit (j - 64) hi
Proof
  PURE_REWRITE_TAC [lanes64_def, word_bit_or, word_bit_lsl] >>
  PURE_REWRITE_TAC [word_bit_thm, dimindex_64, dimindex_128] >>
  Cases_on `j < 64`
  >- (`j < 128 ∧ ¬(64 ≤ j)` by decide_tac >>
      asm_simp_tac bool_ss [w2w, dimindex_64, dimindex_128]) >>
  Cases_on `j < 128`
  >- (`64 ≤ j ∧ j - 64 < 64 ∧ j - 64 < 128` by decide_tac >>
      asm_simp_tac bool_ss [w2w, dimindex_64, dimindex_128]) >>
  `¬(j - 64 < 64)` by decide_tac >> simp[]
QED

(* The low product, unsigned or signed minimum/maximum or difference of a
   pair of dwords, or the absolute value of the second (PABSD; INT32_MIN
   stays). *)
Definition sse4_lane_def:
  sse4_lane op (a:word32) b =
    case op of
      PMULLD => a * b
    | PMINUD => if a <₊ b then a else b
    | PMAXUD => if a <₊ b then b else a
    | PSUBD => a - b
    | PABSD => if b < 0w then -b else b
    | PMINSD => if a < b then a else b
    | PMAXSD => if a < b then b else a
    | _ => a
End

Definition sse4_lanes_def:
  sse4_lanes op a b =
    lanes32 (sse4_lane op (lane32 0 a) (lane32 0 b))
            (sse4_lane op (lane32 1 a) (lane32 1 b))
            (sse4_lane op (lane32 2 a) (lane32 2 b))
            (sse4_lane op (lane32 3 a) (lane32 3 b))
End

(* Sums of adjacent dword pairs, a's below b's. *)
Definition phaddd_def:
  phaddd a b =
    lanes32 (lane32 0 a + lane32 1 a) (lane32 2 a + lane32 3 a)
            (lane32 0 b + lane32 1 b) (lane32 2 b + lane32 3 b)
End

Theorem dword_horizontal_sum:
  lane32 0 (phaddd (phaddd v v) (phaddd v v)) =
    (lane32 0 v + lane32 1 v) + (lane32 2 v + lane32 3 v)
Proof
  simp[phaddd_def, lane32_packed]
QED

(* All ones where a is greater than b, signed. *)
Definition pcmpgtq_lane_def:
  pcmpgtq_lane (a:word64) b = if b < a then -1w else 0w : word64
End

(* The full 64-bit product of two dwords, signed or unsigned. *)
Definition mul32_def:
  mul32 signed (a:word32) (b:word32) : word64 =
    if signed then sw2sw a * sw2sw b else w2w a * w2w b
End

(* PMULDQ (signed) and PMULUDQ: the products of dword lanes 0 and 2. *)
Definition pmul_even_def:
  pmul_even signed a b =
    lanes64 (mul32 signed (lane32 0 a) (lane32 0 b)) (mul32 signed (lane32 2 a) (lane32 2 b))
End

(* A signed dword saturated to an unsigned (PACKUSDW) or signed word. *)
Definition sat16_def:
  sat16 unsigned (x:word32) : word16 =
    if unsigned then (if x < 0w then 0w else if 0xFFFFw < x then 0xFFFFw else w2w x)
    else if x < 0xFFFF8000w then 0x8000w else if 0x7FFFw < x then 0x7FFFw else w2w x
End

(* Dwords i and i + 1 of v, saturated, as the low and high words of a dword. *)
Definition sat_pair_def:
  sat_pair unsigned v i : word32 =
    w2w (sat16 unsigned (lane32 i v)) ‖ (w2w (sat16 unsigned (lane32 (i + 1) v)) << 16)
End

(* PACKUSDW (unsigned) and PACKSSDW: a's four dwords saturated into the low
   four words, b's into the high four. *)
Definition pack_dwords_def:
  pack_dwords unsigned a b =
    lanes32 (sat_pair unsigned a 0) (sat_pair unsigned a 2)
            (sat_pair unsigned b 0) (sat_pair unsigned b 2)
End

Theorem pack_dwords_lanes:
  ∀i. i < 4 ⇒
    (w2w (pack_dwords unsigned a b >>> (16 * i)):word16) =
      sat16 unsigned (lane32 i a) ∧
    (w2w (pack_dwords unsigned a b >>> (16 * (4 + i))):word16) =
      sat16 unsigned (lane32 i b)
Proof
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >>
  simp[pack_dwords_def, lanes32_def, sat_pair_def] >>
  rpt conj_tac >> blastLib.BBLAST_TAC
QED

(* Lane i of eight 16-bit or sixteen 8-bit lanes, lane 0 lowest, and the
   dword of two words, lo lowest. *)
Definition lane16_def:
  lane16 (i:num) (v:word128) : word16 = w2w (v >>> (16 * i))
End

Definition lane8_def:
  lane8 (i:num) (v:word128) : word8 = w2w (v >>> (8 * i))
End

Definition words32_def:
  words32 (lo:word16) (hi:word16) : word32 = w2w lo ‖ (w2w hi << 16)
End

(* PMADDWD dword i: the sum of the signed products of words 2i and 2i + 1.
   It wraps to 0x80000000w only when all four words are -32768. *)
Definition madd_pair_def:
  madd_pair a b i : word32 =
    sw2sw (lane16 (2 * i) a) * sw2sw (lane16 (2 * i) b) +
    sw2sw (lane16 (2 * i + 1) a) * sw2sw (lane16 (2 * i + 1) b)
End

Definition pmaddwd_def:
  pmaddwd a b = lanes32 (madd_pair a b 0) (madd_pair a b 1) (madd_pair a b 2) (madd_pair a b 3)
End

(* PMADDUBSW word i: the products of a's unsigned and b's signed bytes 2i
   and 2i + 1, summed exactly in 32 bits and saturated to a signed word. *)
Definition maddubs_word_def:
  maddubs_word a b i : word16 =
    sat16 F (w2w (lane8 (2 * i) a) * sw2sw (lane8 (2 * i) b) +
             w2w (lane8 (2 * i + 1) a) * sw2sw (lane8 (2 * i + 1) b))
End

Definition pmaddubsw_def:
  pmaddubsw a b =
    lanes32 (words32 (maddubs_word a b 0) (maddubs_word a b 1))
            (words32 (maddubs_word a b 2) (maddubs_word a b 3))
            (words32 (maddubs_word a b 4) (maddubs_word a b 5))
            (words32 (maddubs_word a b 6) (maddubs_word a b 7))
End

(* A signed word saturated to an unsigned byte. *)
Definition sat8_def:
  sat8 (x:word16) : word8 = if x < 0w then 0w else if 0xFFw < x then 0xFFw else w2w x
End

(* Words i..i + 3 of v, saturated, as the bytes of a dword. *)
Definition sat_quad_def:
  sat_quad v i : word32 =
    w2w (sat8 (lane16 i v)) ‖ (w2w (sat8 (lane16 (i + 1) v)) << 8) ‖
    (w2w (sat8 (lane16 (i + 2) v)) << 16) ‖ (w2w (sat8 (lane16 (i + 3) v)) << 24)
End

(* PACKUSWB: a's eight words saturated into the low eight bytes, b's into
   the high eight. *)
Definition pack_words_def:
  pack_words a b = lanes32 (sat_quad a 0) (sat_quad a 4) (sat_quad b 0) (sat_quad b 4)
End

Theorem pmaddwd_lanes:
  ∀i. i < 4 ⇒ lane32 i (pmaddwd a b) = madd_pair a b i
Proof
  rw[pmaddwd_def, lane32_packed] >> `i = 3` by decide_tac >> simp[]
QED

Theorem pmaddubsw_lanes:
  ∀i. i < 8 ⇒ lane16 i (pmaddubsw a b) = maddubs_word a b i
Proof
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >>
  simp[pmaddubsw_def, lanes32_def, words32_def, lane16_def] >>
  rpt conj_tac >> blastLib.BBLAST_TAC
QED

Theorem pack_words_lanes:
  ∀i. i < 8 ⇒
    lane8 i (pack_words a b) = sat8 (lane16 i a) ∧
    lane8 (8 + i) (pack_words a b) = sat8 (lane16 i b)
Proof
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >>
  simp[pack_words_def, lanes32_def, sat_quad_def, lane8_def] >>
  rpt conj_tac >> blastLib.BBLAST_TAC
QED

(* PAVGB, PADDUSB and PSUBUSB on a pair of unsigned bytes: the average
   rounded up, and the sum and difference clamped to 0..255 (num
   subtraction stops at 0). *)
Definition byte_lane_def:
  byte_lane op (x:word8) (y:word8) : word8 =
    case op of
      PAVGB => n2w ((w2n x + w2n y + 1) DIV 2)
    | PADDUSB => n2w (MIN 255 (w2n x + w2n y))
    | PSUBUSB => n2w (w2n x - w2n y)
    | _ => x
End

(* Bytes i..i + 3 of the byte operation, as a dword. *)
Definition byte_quad_def:
  byte_quad op a b i : word32 =
    w2w (byte_lane op (lane8 i a) (lane8 i b)) ‖
    (w2w (byte_lane op (lane8 (i + 1) a) (lane8 (i + 1) b)) << 8) ‖
    (w2w (byte_lane op (lane8 (i + 2) a) (lane8 (i + 2) b)) << 16) ‖
    (w2w (byte_lane op (lane8 (i + 3) a) (lane8 (i + 3) b)) << 24)
End

Definition byte_lanes_def:
  byte_lanes op a b =
    lanes32 (byte_quad op a b 0) (byte_quad op a b 4) (byte_quad op a b 8) (byte_quad op a b 12)
End

(* PAVGW: the average of two unsigned words, rounded up. *)
Definition avg16_def:
  avg16 (x:word16) (y:word16) : word16 = n2w ((w2n x + w2n y + 1) DIV 2)
End

Definition pavgw_def:
  pavgw a b =
    lanes32 (words32 (avg16 (lane16 0 a) (lane16 0 b)) (avg16 (lane16 1 a) (lane16 1 b)))
            (words32 (avg16 (lane16 2 a) (lane16 2 b)) (avg16 (lane16 3 a) (lane16 3 b)))
            (words32 (avg16 (lane16 4 a) (lane16 4 b)) (avg16 (lane16 5 a) (lane16 5 b)))
            (words32 (avg16 (lane16 6 a) (lane16 6 b)) (avg16 (lane16 7 a) (lane16 7 b)))
End

(* EVAL runs ABS_DIFF, which arithmetic leaves out of the compset. *)
val () = computeLib.add_persistent_funs ["arithmetic.ABS_DIFF_def"];

(* The sum of |a_j - b_j| over the unsigned bytes j = i..i + 7. *)
Definition sad8_def:
  sad8 a b i =
    ABS_DIFF (w2n (lane8 i a)) (w2n (lane8 i b)) +
    ABS_DIFF (w2n (lane8 (i + 1) a)) (w2n (lane8 (i + 1) b)) +
    ABS_DIFF (w2n (lane8 (i + 2) a)) (w2n (lane8 (i + 2) b)) +
    ABS_DIFF (w2n (lane8 (i + 3) a)) (w2n (lane8 (i + 3) b)) +
    ABS_DIFF (w2n (lane8 (i + 4) a)) (w2n (lane8 (i + 4) b)) +
    ABS_DIFF (w2n (lane8 (i + 5) a)) (w2n (lane8 (i + 5) b)) +
    ABS_DIFF (w2n (lane8 (i + 6) a)) (w2n (lane8 (i + 6) b)) +
    ABS_DIFF (w2n (lane8 (i + 7) a)) (w2n (lane8 (i + 7) b))
End

(* PSADBW: bytes 0..7's sum in the low qword, bytes 8..15's in the high.
   Each is at most 8 * 255, so bits 63:16 of each qword are 0. *)
Definition psadbw_def:
  psadbw a b = lanes64 (n2w (sad8 a b 0)) (n2w (sad8 a b 8))
End

(* The least of words i..7 of v and m, and its index, k for m: the first
   index wins a tie. *)
Definition minpos_aux_def:
  minpos_aux v (i:num) (m:word16) (k:num) =
    if 8 ≤ i then (m, k)
    else if lane16 i v <₊ m then minpos_aux v (i + 1) (lane16 i v) i
    else minpos_aux v (i + 1) m k
Termination
  qexists_tac `measure (λ(v, i, m, k). 8 - i)` >> simp[] >> decide_tac
End

(* PHMINPOSUW: the least unsigned word of v in bits 15:0, the lowest index
   holding it in bits 18:16, and zeros above. *)
Definition phminposuw_def:
  phminposuw v : word128 =
    case minpos_aux v 1 (lane16 0 v) 0 of (m, k) => w2w m ‖ (n2w k << 16)
End

(* The accumulator is the earliest minimum of the visited prefix. *)
Triviality minpos_aux_first_minimum:
  ∀v i m k.
    i ≤ 8 ∧ k < i ∧ m = lane16 k v ∧
    (∀j. j < i ⇒ w2n m ≤ w2n (lane16 j v)) ∧
    (∀j. j < k ⇒ w2n m < w2n (lane16 j v)) ⇒
    ∃k'. k' < 8 ∧ minpos_aux v i m k = (lane16 k' v, k') ∧
      (∀j. j < 8 ⇒ w2n (lane16 k' v) ≤ w2n (lane16 j v)) ∧
      (∀j. j < k' ⇒ w2n (lane16 k' v) < w2n (lane16 j v))
Proof
  recInduct minpos_aux_ind >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `8 ≤ i`
  >- (`i = 8` by decide_tac >>
      qexists_tac `k` >> gvs[Once minpos_aux_def]) >>
  Cases_on `lane16 i v <₊ m` >>
  PURE_ONCE_REWRITE_TAC [minpos_aux_def] >> gvs[] >>
  first_x_assum irule >>
  fs[WORD_LO] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `j = i` >> fs[] >>
  `j < i` by decide_tac >>
  res_tac >> decide_tac
QED

Theorem phminposuw_low32:
  ∃k. k < 8 ∧
    (∀j. j < 8 ⇒ lane16 k v ≤₊ lane16 j v) ∧
    (∀j. j < k ⇒ lane16 k v <₊ lane16 j v) ∧
    (w2w (lane32 0 (phminposuw v)):word64) =
      w2w (lane16 k v) ‖ (n2w k << 16)
Proof
  mp_tac (Q.SPECL [`v`, `1`, `lane16 0 v`, `0`] minpos_aux_first_minimum) >>
  impl_tac >- (simp[] >> gen_tac >> `j < 1 ⇒ j = 0` by decide_tac >> simp[]) >>
  strip_tac >> qexists_tac `k'` >>
  asm_simp_tac (srw_ss()) [WORD_LS, WORD_LO, phminposuw_def, lane32_def] >>
  `k' < 8 ⇒ k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨
                k' = 4 ∨ k' = 5 ∨ k' = 6 ∨ k' = 7` by decide_tac >>
  res_tac >> fs[] >> blastLib.BBLAST_TAC
QED

Theorem byte_lanes_lanes:
  ∀i. i < 16 ⇒ lane8 i (byte_lanes op a b) = byte_lane op (lane8 i a) (lane8 i b)
Proof
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >>
  rpt conj_tac >>
  simp_tac (bool_ss ++ numSimps.REDUCE_ss)
    [byte_lanes_def, lanes32_def, byte_quad_def, lane8_def] >>
  PURE_ONCE_REWRITE_TAC [GSYM WORD_EQ] >>
  simp_tac (arith_ss ++ fcpLib.FCP_ss)
    [dimindex_8, dimindex_32, dimindex_128, word_bit_thm,
     w2w, word_lsr_def, word_lsl_def, word_or_def]
QED

Theorem pavgw_lanes:
  ∀i. i < 8 ⇒ lane16 i (pavgw a b) = avg16 (lane16 i a) (lane16 i b)
Proof
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >>
  simp[pavgw_def, lanes32_def, words32_def, lane16_def] >>
  rpt conj_tac >> blastLib.BBLAST_TAC
QED

(* The low n bytes of the blend, selected by the high bits of the mask bytes. *)
Definition pblendvb_def:
  pblendvb 0 (a:word128) (b:word128) (mask:word128) = 0w : word128 ∧
  pblendvb (SUC n) a b mask =
    pblendvb n a b mask ‖
    (w2w (w2w ((if word_bit (8 * n + 7) mask then b else a) >>> (8 * n)) : word8)
     << (8 * n))
End

(* Each matched dword lane has every bit set. PCMPGTD compares signed lanes. *)
Definition pcmpd_lane_def:
  pcmpd_lane gt (a:word32) b =
    if (if gt then b < a else a = b) then -1w else 0w : word32
End

Definition pcmpd_def:
  pcmpd gt a b =
    lanes32 (pcmpd_lane gt (lane32 0 a) (lane32 0 b))
            (pcmpd_lane gt (lane32 1 a) (lane32 1 b))
            (pcmpd_lane gt (lane32 2 a) (lane32 2 b))
            (pcmpd_lane gt (lane32 3 a) (lane32 3 b))
End

Definition ptest_flags_def:
  ptest_flags (a:word128) (b:word128) =
    <| CF := (¬a && b = 0w); PF := F; AF := F; ZF := (a && b = 0w); SF := F; OF := F |>
End

(* Lane i of the result is the lane of v that bits 2i+1..2i of imm select. *)
Definition pshufd_def:
  pshufd v (imm:word8) =
    lanes32 (lane32 (w2n ((1 >< 0) imm : word2)) v) (lane32 (w2n ((3 >< 2) imm : word2)) v)
            (lane32 (w2n ((5 >< 4) imm : word2)) v) (lane32 (w2n ((7 >< 6) imm : word2)) v)
End

(* Word k of the four 16-bit words of q. *)
Definition word16_at_def:
  word16_at (q:word64) (k:word2) : word64 = w2w (w2w (q >>> (16 * w2n k)) : word16)
End

(* PSHUFLW, and PSHUFHW if high: word i of the low (high) half of the result
   is the word of v's low (high) half that bits 2i+1..2i of imm select; the
   other half is v's. *)
Definition pshufw_def:
  pshufw high (v:word128) (imm:word8) =
    let q : word64 = if high then w2w (v >>> 64) else w2w v;
        r = word16_at q ((1 >< 0) imm) ‖ (word16_at q ((3 >< 2) imm) << 16) ‖
            (word16_at q ((5 >< 4) imm) << 32) ‖ (word16_at q ((7 >< 6) imm) << 48)
    in
      if high then (w2w r << 64) ‖ w2w (w2w v : word64) else (v >>> 64 << 64) ‖ w2w r
End

(* The low n bytes of the PSHUFB result: byte i is 0 if bit 7 of byte i of c
   is set, and otherwise the byte of v selected by the low bits. *)
Definition pshufb_def:
  pshufb 0 (v:word128) (c:word128) = 0w : word128 ∧
  pshufb (SUC n) v c =
    pshufb n v c ‖
    (if word_bit (8 * n + 7) c then 0w
     else (w2w (w2w (v >>> (8 * w2n (w2w (c >>> (8 * n)) : word4))) : word8) : word128) << (8 * n))
End

Definition pwiden_byte_def:
  pwiden_byte signed (v:word64) n =
    let lane = (w2w (v >>> (8 * n)) : word8) in
      if signed then (sw2sw lane : word32) else w2w lane
End

(* Bytes n and n + 1 of v extended to words, as a dword. *)
Definition pwiden_pair_def:
  pwiden_pair signed v n =
    words32 (w2w (pwiden_byte signed v n)) (w2w (pwiden_byte signed v (n + 1)))
End

(* Extend the low 4 bytes to dwords (S32), the 8 bytes to words (S16) or
   the 2 dwords to qwords. *)
Definition pwiden_def:
  pwiden signed sz (v:word64) =
    if sz = S32 then
      lanes32 (pwiden_byte signed v 0) (pwiden_byte signed v 1)
              (pwiden_byte signed v 2) (pwiden_byte signed v 3)
    else if sz = S16 then
      lanes32 (pwiden_pair signed v 0) (pwiden_pair signed v 2)
              (pwiden_pair signed v 4) (pwiden_pair signed v 6)
    else
      let lo = (w2w v : word32); hi = (w2w (v >>> 32) : word32) in
        if signed then lanes64 (sw2sw lo) (sw2sw hi)
        else lanes64 (w2w lo) (w2w hi)
End

Theorem pwiden16_lanes:
  ∀i. i < 8 ⇒
    lane16 i (pwiden signed S16 v) =
      if signed then sw2sw (w2w (v >>> (8 * i)) : word8) else w2w (w2w (v >>> (8 * i)) : word8)
Proof
  CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >>
  simp[pwiden_def, pwiden_pair_def, pwiden_byte_def, lanes32_def, words32_def, lane16_def] >>
  Cases_on `signed` >> simp[] >> rpt conj_tac >> blastLib.BBLAST_TAC
QED

(* PSLLDQ (left) and PSRLDQ: v shifted by n bytes. A count above 15 clears
   v, as HOL's shifts do. *)
Definition pshiftdq_def:
  pshiftdq left (v:word128) n = if left then v << (8 * n) else v >>> (8 * n)
End

(* The carryless (GF(2)[x]) product of a and the low n bits of b: the XOR
   of a shifted left by i for each set bit i of b below n. *)
Definition clmul_def:
  clmul 0 (a:word64) (b:word64) = 0w : word128 ∧
  clmul (SUC n) a b = clmul n a b ⊕ (if word_bit n b then w2w a << n else 0w)
End

(* PCLMULQDQ: the carryless product of the qword of v1 that bit 0 of imm
   selects and the qword of v2 that bit 4 selects. The product has degree
   at most 126, so bit 127 is 0. *)
Definition pclmul_def:
  pclmul (v1:word128) (v2:word128) (imm:word8) =
    clmul 64 (lane64 (if word_bit 0 imm then 1 else 0) v1)
             (lane64 (if word_bit 4 imm then 1 else 0) v2)
End

(* PALIGNR: the low 128 bits of d:s shifted right by n bytes. A count above
   31 gives 0, as HOL's shift does. *)
Definition palignr_def:
  palignr (d:word128) (s:word128) n = (127 >< 0) (((d @@ s) : 256 word) >>> (8 * n)) : word128
End

(* PSLLD (left) and PSRLD on the 32-bit lanes (S32), PSLLQ and PSRLQ on the
   64-bit lanes (S64), by n. A count of at least the lane width clears
   every lane, as HOL's shifts do. *)
Definition pshift_def:
  pshift left sz (v:word128) n =
    if sz = S32 then
      (if left then lanes32 (lane32 0 v << n) (lane32 1 v << n) (lane32 2 v << n) (lane32 3 v << n)
       else lanes32 (lane32 0 v >>> n) (lane32 1 v >>> n) (lane32 2 v >>> n) (lane32 3 v >>> n))
    else if left then lanes64 (lane64 0 v << n) (lane64 1 v << n)
    else lanes64 (lane64 0 v >>> n) (lane64 1 v >>> n)
End

(* PSRAD: each dword shifted right by n, filling with its sign (all sign bits
   for n ≥ 32). *)
Definition psrad_def:
  psrad (v:word128) n =
    lanes32 (lane32 0 v >> n) (lane32 1 v >> n) (lane32 2 v >> n) (lane32 3 v >> n)
End

Theorem lane32_psrad:
  i < 4 ⇒ lane32 i (psrad v n) = lane32 i v >> n
Proof
  strip_tac >> simp[psrad_def, lane32_packed] >> rw[] >>
  `i = 3` by decide_tac >> simp[]
QED

(* Lanes of w bits (8, 16, 32 or 64) of a 128-bit vector, lane i at bits
   w * i + w - 1 .. w * i. A lane value is held zero-extended in a word128,
   and lane_signed reads it as signed. *)
Definition lane_mask_def:
  lane_mask w = (1w << w) - 1w : word128
End

Definition lane_def:
  lane w i (v:word128) = (v >>> (w * i)) && lane_mask w
End

Definition lane_signed_def:
  lane_signed w (x:word128) = if word_bit (w - 1) x then x - (1w << w) else x
End

(* x, read as signed, clamped to the signed or unsigned range of w bits. *)
Definition saturate_def:
  saturate signed w (x:word128) =
    let lo = if signed then -(1w << (w - 1)) else 0w;
        hi = if signed then (1w << (w - 1)) - 1w else lane_mask w
    in
      if x < lo then lo else if hi < x then hi else x
End

(* Operations on a pair of lanes x and y. The comparisons give all ones
   when they hold. LaneAddS and LaneSubS saturate to the signed range,
   LaneAddUS and LaneSubUS to the unsigned one. LaneAbs is the absolute
   value of y (the most negative value stays), LaneSign x negated, kept or
   cleared as y is negative, positive or zero, and LaneMulHrs the rounded
   high half of the product, scaled by 2 (PMULHRSW). *)
Datatype:
  lane_op = LaneAdd | LaneSub | LaneAddS | LaneSubS | LaneAddUS | LaneSubUS | LaneEq | LaneGt
          | LaneMinU | LaneMaxU | LaneMinS | LaneMaxS | LaneMulLow | LaneMulHigh
          | LaneMulHighU | LaneAbs | LaneSign | LaneMulHrs
End

Definition lane_result_def:
  lane_result op w (x:word128) (y:word128) =
    let sx = lane_signed w x; sy = lane_signed w y in
      case op of
        LaneAdd => x + y
      | LaneSub => x - y
      | LaneAddS => saturate T w (sx + sy)
      | LaneSubS => saturate T w (sx - sy)
      | LaneAddUS => saturate F w (x + y)
      | LaneSubUS => saturate F w (x - y)
      | LaneEq => if x = y then -1w else 0w
      | LaneGt => if sy < sx then -1w else 0w
      | LaneMinU => if x <₊ y then x else y
      | LaneMaxU => if x <₊ y then y else x
      | LaneMinS => if sx < sy then x else y
      | LaneMaxS => if sx < sy then y else x
      | LaneMulLow => x * y
      | LaneMulHigh => (sx * sy) >> w
      | LaneMulHighU => (x * y) >>> w
      | LaneAbs => if sy < 0w then -y else y
      | LaneSign => if sy < 0w then -x else if y = 0w then 0w else x
      | LaneMulHrs => (((sx * sy) >> (w - 2)) + 1w) >> 1
End

(* The low n lanes of op applied to the pairs of adjacent lanes of v: lane
   i is op of lanes 2i and 2i + 1 (PHADD and PHSUB). *)
Definition hlanes_def:
  hlanes op w 0 (v:word128) = 0w : word128 ∧
  hlanes op w (SUC n) v =
    hlanes op w n v ‖ ((lane_result op w (lane w (2 * n) v) (lane w (2 * n + 1) v) && lane_mask w)
                       << (w * n))
End

(* The low n w-bit lanes of v, sign- or zero-extended to k bits each
   (PMOVSX and PMOVZX). *)
Definition extend_lanes_def:
  extend_lanes signed w k 0 (v:word128) = 0w : word128 ∧
  extend_lanes signed w k (SUC n) v =
    extend_lanes signed w k n v ‖
    (((if signed then lane_signed w (lane w n v) else lane w n v) && lane_mask k) << (k * n))
End

(* The low n w-bit lanes of a, each replaced by b's where its bit of imm is
   set (BLENDPS, BLENDPD, PBLENDW, and INSERTPS's zero mask). *)
Definition blend_lanes_def:
  blend_lanes w 0 (a:word128) (b:word128) (imm:word8) = 0w : word128 ∧
  blend_lanes w (SUC n) a b imm =
    blend_lanes w n a b imm ‖ (lane w n (if word_bit n imm then b else a) << (w * n))
End

(* The absolute difference of byte i of a and byte j of b. *)
Definition sad_byte_def:
  sad_byte (a:word128) (b:word128) i j =
    let x = lane 8 i a; y = lane 8 j b in if x <₊ y then y - x else x - y
End

(* The sum of the absolute differences of bytes i..i+3 of a and j..j+3 of
   b. *)
Definition sad4_def:
  sad4 a b i j =
    sad_byte a b i j + sad_byte a b (i + 1) (j + 1) + sad_byte a b (i + 2) (j + 2) +
    sad_byte a b (i + 3) (j + 3)
End

Definition mpsad_words_def:
  mpsad_words a b i j 0 = 0w : word128 ∧
  mpsad_words a b i j (SUC n) = mpsad_words a b i j n ‖ (sad4 a b (i + n) j << (16 * n))
End

(* MPSADBW: word i is the sum of the absolute differences of a's bytes from
   4 * imm[2] + i and b's four bytes from 4 * imm[1:0]. *)
Definition mpsadbw_def:
  mpsadbw a b (imm:word8) =
    mpsad_words a b (if word_bit 2 imm then 4 else 0) (4 * w2n ((1 >< 0) imm : word2)) 8
End

(* The low n w-bit lanes of op applied lane by lane to a and b. *)
Definition lanewise_def:
  lanewise op w 0 (a:word128) (b:word128) = 0w : word128 ∧
  lanewise op w (SUC n) a b =
    lanewise op w n a b ‖ ((lane_result op w (lane w n a) (lane w n b) && lane_mask w) << (w * n))
End

(* The low n pairs of lanes k, k + 1, ... of a and b, interleaved, a's
   first (PUNPCKL*, k = 0; PUNPCKH*, k half the lane count). *)
Definition interleave_def:
  interleave w k 0 (a:word128) (b:word128) = 0w : word128 ∧
  interleave w k (SUC n) a b =
    interleave w k n a b ‖ (lane w (k + n) a << (2 * w * n)) ‖
    (lane w (k + n) b << (2 * w * n + w))
End

(* The low n lanes of v narrowed to half their width with signed
   saturation. *)
Definition narrow_def:
  narrow w 0 (v:word128) = 0w : word128 ∧
  narrow w (SUC n) v =
    narrow w n v ‖
    ((saturate T (w DIV 2) (lane_signed w (lane w n v)) && lane_mask (w DIV 2)) << (w DIV 2 * n))
End

(* A lane shifted by c: a count of at least w clears it (SHL, SHR) or
   fills it with its sign (SAR). *)
Definition lane_shift_def:
  lane_shift sh w (x:word128) c =
    case sh of
      SHL => if c < w then x << c else 0w
    | SHR => if c < w then x >>> c else 0w
    | SAR => lane_signed w x >> MIN c (w - 1)
End

Definition shift_lanes_def:
  shift_lanes sh w 0 (v:word128) c = 0w : word128 ∧
  shift_lanes sh w (SUC n) v c =
    shift_lanes sh w n v c ‖ ((lane_shift sh w (lane w n v) c && lane_mask w) << (w * n))
End

(* v with its w-bit lane i replaced by the low w bits of x. *)
Definition insert_lane_def:
  insert_lane w i (v:word128) (x:word128) =
    (v && ¬(lane_mask w << (w * i))) ‖ ((x && lane_mask w) << (w * i))
End

(* PCMPESTRI, PCMPESTRM, PCMPISTRI and PCMPISTRM (SDM Vol. 2, 4.1): imm[0]
   picks bytes (16 elements) or words (8), imm[1] unsigned or signed
   elements, imm[3:2] the aggregation, imm[5:4] the polarity and imm[6] the
   index or mask form. a is the first operand with la valid elements, b
   the second with lb. *)

(* Element i of v, sign-extended for the signed formats. *)
Definition str_elem_def:
  str_elem (imm:word8) i (v:word128) =
    let w = if word_bit 0 imm then 16 else 8 in
      if word_bit 1 imm then lane_signed w (lane w i v) else lane w i v
End

Definition str_le_def:
  str_le (imm:word8) (x:word128) y = if word_bit 1 imm then x ≤ y else x ≤₊ y
End

(* Equal any: one of the first k elements of a, if valid, equals e. *)
Definition str_any_def:
  str_any imm a la e 0 = F ∧
  str_any imm a la e (SUC i) = (str_any imm a la e i ∨ i < la ∧ str_elem imm i a = e)
End

(* Ranges: e lies in one of the first k ranges a[2i]..a[2i + 1] with both
   ends valid. *)
Definition str_ranges_def:
  str_ranges imm a la e 0 = F ∧
  str_ranges imm a la e (SUC i) =
    (str_ranges imm a la e i ∨
     2 * i + 1 < la ∧ str_le imm (str_elem imm (2 * i) a) e ∧
     str_le imm e (str_elem imm (2 * i + 1) a))
End

(* Equal ordered at element j of b: each of the first k elements of a
   equals b's element k places after j, an invalid element of a matching
   anything and an invalid element of b only an invalid one of a. *)
Definition str_ordered_def:
  str_ordered imm a la b lb j 0 = T ∧
  str_ordered imm a la b lb j (SUC k) =
    (str_ordered imm a la b lb j k ∧
     (la ≤ k ∨ j + k < lb ∧ str_elem imm k a = str_elem imm (j + k) b))
End

(* Bit j of IntRes2, for n elements. Equal each compares two invalid
   elements as equal, a valid and an invalid one as different. *)
Definition str_bit_def:
  str_bit imm a la b lb n j =
    let e = str_elem imm j b;
        agg = w2n ((3 >< 2) imm : word2);
        pol = w2n ((5 >< 4) imm : word2);
        r = (if agg = 0 then j < lb ∧ str_any imm a la e n
             else if agg = 1 then j < lb ∧ str_ranges imm a la e (n DIV 2)
             else if agg = 2 then
               (if j < la ∧ j < lb then str_elem imm j a = e else la ≤ j ∧ lb ≤ j)
             else str_ordered imm a la b lb j (n - j))
    in
      if pol = 1 ∨ pol = 3 ∧ j < lb then ¬r else r
End

(* The low k bits of IntRes2. *)
Definition str_mask_def:
  str_mask imm a la b lb n 0 = 0w : word16 ∧
  str_mask imm a la b lb n (SUC j) =
    str_mask imm a la b lb n j ‖ (if str_bit imm a la b lb n j then 1w << j else 0w)
End

(* The explicit length in x, read as an sz-bit signed value: its absolute
   value, saturated to n. *)
Definition str_elen_def:
  str_elen sz n (x:word64) =
    let y = (if sz = S64 then x else sw2sw (w2w x : word32));
        ay = if word_msb y then -y else y
    in
      if n2w n <₊ ay then n else w2n ay
End

(* The implicit length among the first k elements of v: up to its first
   null element. *)
Definition str_ilen_def:
  str_ilen imm v 0 = 0 ∧
  str_ilen imm v (SUC i) =
    let k = str_ilen imm v i in if k < i ∨ str_elem imm i v = 0w then k else SUC i
End

(* The index of the lowest (or, with msb, highest) set bit among the low k
   bits of m, or n if none is set. *)
Definition str_index_def:
  str_index msb (m:word16) n 0 = n ∧
  str_index msb m n (SUC i) =
    let k = str_index msb m n i in if word_bit i m ∧ (msb ∨ k = n) then i else k
End

(* The low k bits of m, each widened to a w-bit lane of ones or zeros. *)
Definition expand_mask_def:
  expand_mask w 0 (m:word16) = 0w : word128 ∧
  expand_mask w (SUC j) m =
    expand_mask w j m ‖ (if word_bit j m then lane_mask w << (w * j) else 0w)
End

(* INSERTPS: dword imm[7:6] of b into dword imm[5:4] of a, then the dwords
   imm[3:0] selects cleared. *)
Definition insertps_def:
  insertps a b (imm:word8) =
    blend_lanes 32 4 (insert_lane 32 (w2n ((5 >< 4) imm : word2)) a
                                  (lane 32 (w2n ((7 >< 6) imm : word2)) b)) 0w imm
End

(* MOVSLDUP (k = 0) and MOVSHDUP (k = 1): dword k and k + 2 of v, each
   twice. *)
Definition dup_lanes32_def:
  dup_lanes32 k (v:word128) =
    let lo = lane 32 k v; hi = lane 32 (k + 2) v in
      lo ‖ (lo << 32) ‖ (hi << 64) ‖ (hi << 96)
End

(* The source bytes a Pbinop reads from memory: 16 (aligned) unless the
   operation uses only the low half or quarter. MOVSS, MOVSD, MOVHLPS and
   MOVLHPS have only register forms. *)
Definition pbinop_bytes_def:
  pbinop_bytes op =
    case op of
      PMOVSXBD => 4n
    | PMOVZXBD => 4
    | PMOVSXBW => 8
    | PMOVZXBW => 8
    | PMOVSXDQ => 8
    | PMOVZXDQ => 8
    | MOVQ => 8
    | MOVDDUP => 8
    | PMOVSXBQ => 2
    | PMOVZXBQ => 2
    | PMOVSXWD => 8
    | PMOVZXWD => 8
    | PMOVSXWQ => 4
    | PMOVZXWQ => 4
    | _ => 16
End

(* The source bytes a PbinopImm reads from memory: 16 (aligned) but for
   INSERTPS's dword. *)
Definition pimm_bytes_def:
  pimm_bytes op = if op = INSERTPS then 4n else 16
End

Definition gf256_mul_def:
  gf256_mul 0 (a:word8) (b:word8) = 0w : word8 ∧
  gf256_mul (SUC n) a b =
    (if word_bit 0 b then a else 0w) ?? gf256_mul n (Mult$xtime a) (b >>> 1)
End

(* Inversion in the AES field is x^254, which also maps zero to zero. *)
Definition gf256_inv_def:
  gf256_inv x =
    let x2 = gf256_mul 8 x x;
        x3 = gf256_mul 8 x2 x;
        x6 = gf256_mul 8 x3 x3;
        x7 = gf256_mul 8 x6 x;
        x14 = gf256_mul 8 x7 x7;
        x15 = gf256_mul 8 x14 x;
        x30 = gf256_mul 8 x15 x15;
        x60 = gf256_mul 8 x30 x30;
        x120 = gf256_mul 8 x60 x60;
        x127 = gf256_mul 8 x120 x7
    in gf256_mul 8 x127 x127
End

Definition gf256_affine_def:
  gf256_affine 0 (a:word8) (matrix:word64) = 0w : word8 ∧
  gf256_affine (SUC n) a matrix =
    let row = w2w (matrix >>> (8 * (7 - n))) : word8;
        x = a && row;
        x = x ?? (x >>> 4);
        x = x ?? (x >>> 2);
        x = x ?? (x >>> 1)
    in gf256_affine n a matrix ‖ ((x && 1w) << n)
End

Definition gfni_result_def:
  gfni_result op 0 (a:word128) (b:word128) (imm:word8) = 0w : word128 ∧
  gfni_result op (SUC n) a b imm =
    let x = w2w (lane 8 n a);
        byte = case op of
                 GF2P8MULB => gf256_mul 8 x (w2w (lane 8 n b))
               | GF2P8AFFINEQB => gf256_affine 8 x (lane64 (n DIV 8) b) ?? imm
               | GF2P8AFFINEINVQB => gf256_affine 8 (gf256_inv x) (lane64 (n DIV 8) b) ?? imm
    in gfni_result op n a b imm ‖ ((w2w byte : word128) << (8 * n))
End

Definition vnni_products_def:
  vnni_products w signed 0 i (a:word128) (b:word128) = 0w : word128 ∧
  vnni_products w signed (SUC n) i a b =
    let x = lane w (i + n) a; y = lane_signed w (lane w (i + n) b)
    in (if signed then lane_signed w x else x) * y + vnni_products w signed n i a b
End

Definition vnni_lane_def:
  vnni_lane op i dst a b : word32 =
    let signed = (op = VPDPWSSD ∨ op = VPDPWSSDS);
        sum = vnni_products (if signed then 16 else 8) signed
                            (if signed then 2 else 4) (i * (if signed then 2 else 4)) a b;
        acc = lane_signed 32 (lane 32 i dst) + sum
    in w2w (if op = VPDPBUSDS ∨ op = VPDPWSSDS then saturate T 32 acc else acc)
End

Definition vnni_result_def:
  vnni_result op dst a b =
    lanes32 (vnni_lane op 0 dst a b) (vnni_lane op 1 dst a b)
            (vnni_lane op 2 dst a b) (vnni_lane op 3 dst a b)
End

(* The low width bits give the result of op on destination a and source b,
   for widths 64 and 128. A shift counts by the low qword of b. Counts from 128 up shift as 128 does (every lane is
   cleared or filled with its sign), which keeps cv_eval's 2 ** count of a
   left shift small. *)
Definition pbinop_result_def:
  pbinop_result width op (a:word128) (b:word128) =
    let count = MIN (w2n (lane64 0 b)) 128 in
    case op of
      PXOR => a ⊕ b
    | PADDD => paddd a b
    | PADDQ => paddq a b
    | PAND => a && b
    | POR => a ‖ b
    | PCMPEQB => bytes_eq 16 a b
    | PMULLD => sse4_lanes PMULLD a b
    | PMINUD => sse4_lanes PMINUD a b
    | PMAXUD => sse4_lanes PMAXUD a b
    | PSUBD => sse4_lanes PSUBD a b
    | PSUBQ => lanes64 (lane64 0 a - lane64 0 b) (lane64 1 a - lane64 1 b)
    | PABSD => sse4_lanes PABSD a b
    | PHADDD => hlanes LaneAdd 32 (width DIV 64) a ‖
                (hlanes LaneAdd 32 (width DIV 64) b << (width DIV 2))
    | PCMPGTQ => lanes64 (pcmpgtq_lane (lane64 0 a) (lane64 0 b))
                         (pcmpgtq_lane (lane64 1 a) (lane64 1 b))
    | PMULUDQ => pmul_even F a b
    | PMULDQ => pmul_even T a b
    | PMINSD => sse4_lanes PMINSD a b
    | PMAXSD => sse4_lanes PMAXSD a b
    | PACKUSDW => pack_dwords T a b
    | PACKSSDW => if width = 64 then w2w (sat_pair F a 0) ‖ (w2w (sat_pair F b 0) << 32)
                 else pack_dwords F a b
    | PMADDWD => pmaddwd a b
    | PMADDUBSW => pmaddubsw a b
    | PACKUSWB => if width = 64 then w2w (sat_quad a 0) ‖ (w2w (sat_quad b 0) << 32)
                else pack_words a b
    | PSADBW => psadbw a b
    | PAVGB => byte_lanes PAVGB a b
    | PAVGW => pavgw a b
    | PADDUSB => byte_lanes PADDUSB a b
    | PSUBUSB => byte_lanes PSUBUSB a b
    | PHMINPOSUW => phminposuw b
    | PADDB => lanewise LaneAdd 8 (width DIV 8) a b
    | PADDW => lanewise LaneAdd 16 (width DIV 16) a b
    | PSUBB => lanewise LaneSub 8 (width DIV 8) a b
    | PSUBW => lanewise LaneSub 16 (width DIV 16) a b
    | PADDSB => lanewise LaneAddS 8 (width DIV 8) a b
    | PADDSW => lanewise LaneAddS 16 (width DIV 16) a b
    | PSUBSB => lanewise LaneSubS 8 (width DIV 8) a b
    | PSUBSW => lanewise LaneSubS 16 (width DIV 16) a b
    | PADDUSW => lanewise LaneAddUS 16 (width DIV 16) a b
    | PSUBUSW => lanewise LaneSubUS 16 (width DIV 16) a b
    | PCMPEQW => lanewise LaneEq 16 (width DIV 16) a b
    | PCMPEQD => pcmpd F a b
    | PCMPGTB => lanewise LaneGt 8 (width DIV 8) a b
    | PCMPGTW => lanewise LaneGt 16 (width DIV 16) a b
    | PCMPGTD => pcmpd T a b
    | PMINUB => lanewise LaneMinU 8 (width DIV 8) a b
    | PMAXUB => lanewise LaneMaxU 8 (width DIV 8) a b
    | PMINSW => lanewise LaneMinS 16 (width DIV 16) a b
    | PMAXSW => lanewise LaneMaxS 16 (width DIV 16) a b
    | PANDN => ¬a && b
    | PMULLW => lanewise LaneMulLow 16 (width DIV 16) a b
    | PMULHW => lanewise LaneMulHigh 16 (width DIV 16) a b
    | PMULHUW => lanewise LaneMulHighU 16 (width DIV 16) a b
    | PACKSSWB => narrow 16 (width DIV 16) a ‖ (narrow 16 (width DIV 16) b << (width DIV 2))
    | PUNPCKLBW => interleave 8 0 (width DIV 16) a b
    | PUNPCKLWD => interleave 16 0 (width DIV 32) a b
    | PUNPCKLDQ => interleave 32 0 (width DIV 64) a b
    | PUNPCKLQDQ => interleave 64 0 (width DIV 128) a b
    | PUNPCKHBW => interleave 8 (width DIV 16) (width DIV 16) a b
    | PUNPCKHWD => interleave 16 (width DIV 32) (width DIV 32) a b
    | PUNPCKHDQ => interleave 32 (width DIV 64) (width DIV 64) a b
    | PUNPCKHQDQ => interleave 64 (width DIV 128) (width DIV 128) a b
    | PSLLW => shift_lanes SHL 16 (width DIV 16) a count
    | PSLLD => pshift T S32 a count
    | PSLLQ => pshift T S64 a count
    | PSRLW => shift_lanes SHR 16 (width DIV 16) a count
    | PSRLD => pshift F S32 a count
    | PSRLQ => pshift F S64 a count
    | PSRAW => shift_lanes SAR 16 (width DIV 16) a count
    | PSRAD => psrad a count
    | PSLLDQ => pshiftdq T a count
    | PSRLDQ => pshiftdq F a count
    | PSHUFB => pshufb (width DIV 8) a (if width = 64 then b && ¬0x0808080808080808w else b)
    | AESIMC => aes_imc_result b
    | PMOVSXBW => pwiden T S16 (w2w b)
    | PMOVSXBD => pwiden T S32 (w2w b)
    | PMOVSXDQ => pwiden T S64 (w2w b)
    | PMOVZXBW => pwiden F S16 (w2w b)
    | PMOVZXBD => pwiden F S32 (w2w b)
    | PMOVZXDQ => pwiden F S64 (w2w b)
    | MOVQ => w2w (lane64 0 b)
    | MOVSS => insert_lane 32 0 a b
    | MOVSD => insert_lane 64 0 a b
    | MOVHLPS => insert_lane 64 0 a (lane 64 1 b)
    | MOVLHPS => insert_lane 64 1 a b
    | MOVDDUP => lane 64 0 b ‖ (lane 64 0 b << 64)
    | MOVSLDUP => dup_lanes32 0 b
    | MOVSHDUP => dup_lanes32 1 b
    | PABSB => lanewise LaneAbs 8 (width DIV 8) a b
    | PABSW => lanewise LaneAbs 16 (width DIV 16) a b
    | PSIGNB => lanewise LaneSign 8 (width DIV 8) a b
    | PSIGNW => lanewise LaneSign 16 (width DIV 16) a b
    | PSIGND => lanewise LaneSign 32 (width DIV 32) a b
    | PMULHRSW => lanewise LaneMulHrs 16 (width DIV 16) a b
    | PHADDW => hlanes LaneAdd 16 (width DIV 32) a ‖
                 (hlanes LaneAdd 16 (width DIV 32) b << (width DIV 2))
    | PHADDSW => hlanes LaneAddS 16 (width DIV 32) a ‖
                 (hlanes LaneAddS 16 (width DIV 32) b << (width DIV 2))
    | PHSUBW => hlanes LaneSub 16 (width DIV 32) a ‖
                 (hlanes LaneSub 16 (width DIV 32) b << (width DIV 2))
    | PHSUBD => hlanes LaneSub 32 (width DIV 64) a ‖
                 (hlanes LaneSub 32 (width DIV 64) b << (width DIV 2))
    | PHSUBSW => hlanes LaneSubS 16 (width DIV 32) a ‖
                 (hlanes LaneSubS 16 (width DIV 32) b << (width DIV 2))
    | PCMPEQQ => lanewise LaneEq 64 (width DIV 64) a b
    | PMINSB => lanewise LaneMinS 8 (width DIV 8) a b
    | PMAXSB => lanewise LaneMaxS 8 (width DIV 8) a b
    | PMINUW => lanewise LaneMinU 16 (width DIV 16) a b
    | PMAXUW => lanewise LaneMaxU 16 (width DIV 16) a b
    | PMOVSXBQ => extend_lanes T 8 64 (width DIV 64) b
    | PMOVSXWD => extend_lanes T 16 32 (width DIV 32) b
    | PMOVSXWQ => extend_lanes T 16 64 (width DIV 64) b
    | PMOVZXBQ => extend_lanes F 8 64 (width DIV 64) b
    | PMOVZXWD => extend_lanes F 16 32 (width DIV 32) b
    | PMOVZXWQ => extend_lanes F 16 64 (width DIV 64) b
End

(* The result of op with destination a, source b and immediate imm. *)
Definition pimm_result_def:
  pimm_result width op (a:word128) (b:word128) (imm:word8) =
    case op of
      PSHUFW => pshufw F b imm
    | PSHUFD => pshufd b imm
    | PSHUFLW => pshufw F b imm
    | PSHUFHW => pshufw T b imm
    | PALIGNR =>
        if width = 64 then ((a << 64) ‖ (b && lane_mask 64)) >>> (8 * w2n imm)
        else palignr a b (w2n imm)
    | PCLMULQDQ => pclmul a b imm
    | AESKEYGENASSIST => aes_keygen_assist b imm
    | SHUFPS => lane 32 (w2n ((1 >< 0) imm : word2)) a ‖ (lane 32 (w2n ((3 >< 2) imm : word2)) a << 32) ‖
                (lane 32 (w2n ((5 >< 4) imm : word2)) b << 64) ‖
                (lane 32 (w2n ((7 >< 6) imm : word2)) b << 96)
    | SHUFPD => lane 64 (if word_bit 0 imm then 1 else 0) a ‖
                (lane 64 (if word_bit 1 imm then 1 else 0) b << 64)
    | BLENDPS => blend_lanes 32 4 a b imm
    | BLENDPD => blend_lanes 64 2 a b imm
    | PBLENDW => blend_lanes 16 8 a b imm
    | MPSADBW => mpsadbw a b imm
    | INSERTPS => insertps a b imm
End

Definition size_mask_def:
  size_mask S8 = 0xFFw : word64 ∧
  size_mask S16 = 0xFFFFw ∧
  size_mask S32 = 0xFFFFFFFFw ∧
  size_mask S64 = 0xFFFFFFFFFFFFFFFFw
End

Definition size_bytes_def:
  size_bytes S8 = 1n ∧
  size_bytes S16 = 2 ∧
  size_bytes S32 = 4 ∧
  size_bytes S64 = 8
End

Definition sign_bit_def:
  sign_bit S8 (w:word64) = word_bit 7 w ∧
  sign_bit S16 w = word_bit 15 w ∧
  sign_bit S32 w = word_bit 31 w ∧
  sign_bit S64 w = word_bit 63 w
End

(* The low size bits of w, sign-extended. *)
Definition sign_extend_def:
  sign_extend S8 (w:word64) = (sw2sw (w2w w : word8) : word64) ∧
  sign_extend S16 w = sw2sw (w2w w : word16) ∧
  sign_extend S32 w = sw2sw (w2w w : word32) ∧
  sign_extend S64 w = w
End

(* A register after writing v at a size: 8- and 16-bit writes keep the
   other bits, 32-bit writes clear the upper half. *)
Definition merge_reg_def:
  merge_reg S8 (old:word64) v = (old && ¬0xFFw) ‖ (v && 0xFFw) ∧
  merge_reg S16 old v = (old && ¬0xFFFFw) ‖ (v && 0xFFFFw) ∧
  merge_reg S32 old v = v && 0xFFFFFFFFw ∧
  merge_reg S64 old v = v
End

Definition count_bits_def:
  count_bits 0 (w:word64) = 0n ∧
  count_bits (SUC n) w = (if word_bit n w then 1 else 0) + count_bits n w
End

Definition even_parity_def:
  even_parity w ⇔ EVEN (count_bits 8 w)
End

(* Result and flags of op on size-masked operands a and b, with carry in c
   (for ADC and SBB). u supplies the flags the architecture leaves
   undefined: AF after OR, AND, XOR and TEST. *)
Definition binop_result_def:
  binop_result (u:eflags) c sz op (a:word64) b =
    let r = (case op of
               ADD => a + b
             | OR => a ‖ b
             | ADC => a + b + (if c then 1w else 0w)
             | SBB => a - b - (if c then 1w else 0w)
             | AND => a && b
             | SUB => a - b
             | XOR => a ⊕ b
             | CMP => a - b
             | TEST => a && b) && size_mask sz;
        logic = (op = OR ∨ op = AND ∨ op = XOR ∨ op = TEST);
        sub = (op = SUB ∨ op = SBB ∨ op = CMP);
        sa = sign_bit sz a; sb = sign_bit sz b; sr = sign_bit sz r
    in
      (r, <| CF := (if logic then F
                    else if op = ADC then r <₊ a ∨ c ∧ r = a
                    else if op = SBB then a <₊ b ∨ c ∧ a = b
                    else if sub then a <₊ b else r <₊ a);
             PF := even_parity r;
             AF := (if logic then u.AF else word_bit 4 (a ⊕ b ⊕ r));
             ZF := (r = 0w);
             SF := sr;
             OF := (if logic then F
                    else if sub then sa ≠ sb ∧ sr ≠ sa
                    else sa = sb ∧ sr ≠ sa) |>)
End

(* Both ADX instructions use unsigned carry, including ADOX's OF chain. *)
Definition adx_result_def:
  adx_result c sz (a:word64) b =
    let r = (a + b + (if c then 1w else 0w)) && size_mask sz in
      (r, r <₊ a ∨ c ∧ r = a)
End

Theorem arithmetic_flags_defined:
  op = ADD ∨ op = ADC ∨ op = SUB ∨ op = SBB ∨ op = CMP ⇒
  binop_result u c sz op a b = binop_result u' c sz op a b
Proof
  rw[binop_result_def]
QED

Definition writes_result_def:
  writes_result op ⇔ op ≠ CMP ∧ op ≠ TEST
End

(* Result and flags of shifting the size-masked a by count, masked to 5 bits
   (6 at 64 bits). A masked count of 0 leaves the flags f; otherwise AF, OF
   after counts above 1, and CF after SHL or SHR by the width or more come
   from u. *)
Definition shift_result_def:
  shift_result (u:eflags) (f:eflags) sz op (a:word64) (count:word8) =
    let c = w2n (count && (if sz = S64 then 63w else 31w));
        r = (case op of
               SHL => a << c
             | SHR => a >>> c
             | SAR => sign_extend sz a >> c) && size_mask sz;
        n = 8 * size_bytes sz
    in
      if c = 0 then (r, f)
      else
        (r, <| CF := (if op = SAR then word_bit (c - 1) (sign_extend sz a)
                      else if n ≤ c then u.CF
                      else if op = SHL then word_bit (n - c) a
                      else word_bit (c - 1) a);
               PF := even_parity r;
               AF := u.AF;
               ZF := (r = 0w);
               SF := sign_bit sz r;
               OF := (if c ≠ 1 then u.OF
                      else if op = SHL then sign_bit sz a ≠ word_bit (n - 2) a
                      else if op = SHR then sign_bit sz a
                      else F) |>)
End

(* Result and flags of rotating the size-masked a by count, masked to 5 bits
   (6 at 64 bits): ROL and ROR by the masked count modulo the width; RCL and
   RCR rotate the width + 1 bits of CF and a, by the masked count modulo
   width + 1. A masked count of 0 leaves the flags f; otherwise CF is the
   bit rotated last (into CF, for RCL and RCR), OF is defined at count 1
   and comes from u above it, and PF, AF, ZF and SF keep their values. *)
Definition rotate_result_def:
  rotate_result (u:eflags) (f:eflags) op sz (a:word64) (count:word8) =
    let c = w2n (count && (if sz = S64 then 63w else 31w));
        n = 8 * size_bytes sz;
        t = (if op = ROL ∨ op = ROR then c MOD n else c MOD (n + 1));
        cin : word64 = if f.CF then 1w else 0w;
        r = (case op of
               ROL => (a << t) ‖ (a >>> (n - t))
             | ROR => (a >>> t) ‖ (a << (n - t))
             | RCL => if t = 0 then a else (a << t) ‖ (cin << (t - 1)) ‖ (a >>> (n + 1 - t))
             | RCR => if t = 0 then a else (a >>> t) ‖ (cin << (n - t)) ‖ (a << (n + 1 - t))) &&
            size_mask sz;
        carry = (case op of
                   ROL => word_bit 0 r
                 | ROR => word_bit (n - 1) r
                 | RCL => if t = 0 then f.CF else word_bit (n - t) a
                 | RCR => if t = 0 then f.CF else word_bit (t - 1) a)
    in
      if c = 0 then (r, f)
      else
        (r, f with <| CF := carry;
                      OF := (if c ≠ 1 then u.OF
                             else if op = ROL ∨ op = RCL then word_bit (n - 1) r ≠ carry
                             else word_bit (n - 1) r ≠ word_bit (n - 2) r) |>)
End

Triviality rotate_right_shifts:
  n < dimindex(:'a) ⇒
  (x:'a word) #>> n = (x >>> n) ‖ (x << (dimindex(:'a) - n))
Proof
  strip_tac >>
  simp[fcpTheory.CART_EQ, word_ror_def, word_lsr_def, word_lsl_def,
       word_or_def, fcpTheory.FCP_BETA] >>
  rpt strip_tac >> Cases_on `i + n < dimindex(:'a)`
  >- (`¬(dimindex(:'a) - n ≤ i)` by decide_tac >> simp[LESS_MOD]) >>
  `dimindex(:'a) - n ≤ i ∧ i + n - dimindex(:'a) < dimindex(:'a)` by decide_tac >>
  `(i + n) MOD dimindex(:'a) = i + n - dimindex(:'a)` by
    (qspecl_then [`dimindex(:'a)`, `i + n - dimindex(:'a)`]
       mp_tac ADD_MODULUS_LEFT >>
     `i + n - dimindex(:'a) + dimindex(:'a) = i + n` by decide_tac >>
     simp[LESS_MOD]) >>
  `i - (dimindex(:'a) - n) = i + n - dimindex(:'a)` by decide_tac >> simp[]
QED

Triviality rotate_left_shifts:
  n < dimindex(:'a) ⇒
  (x:'a word) #<< n = (x << n) ‖ (x >>> (dimindex(:'a) - n))
Proof
  strip_tac >> Cases_on `n = 0`
  >- simp[SHIFT_ZERO, LSR_LIMIT, WORD_OR_CLAUSES] >>
  simp[word_rol_def, LESS_MOD] >>
  `dimindex(:'a) - n < dimindex(:'a)` by decide_tac >>
  `dimindex(:'a) - (dimindex(:'a) - n) = n` by decide_tac >>
  drule_then (qspec_then `x` mp_tac) rotate_right_shifts >>
  simp[] >> metis_tac[WORD_OR_COMM]
QED

Triviality rotate32_shifts:
  n < 32 ⇒
  ((((w2w x:word64) >>> n) ‖ ((w2w x:word64) << (32 - n))) && 0xFFFFFFFFw =
    w2w ((x:word32) #>> n)) ∧
  ((((w2w x:word64) << n) ‖ ((w2w x:word64) >>> (32 - n))) && 0xFFFFFFFFw =
    w2w ((x:word32) #<< n))
Proof
  strip_tac >>
  `(x:word32) #>> n = (x >>> n) ‖ (x << (32 - n))` by
    (mp_tac (INST_TYPE [alpha |-> ``:32``] rotate_right_shifts) >> simp[]) >>
  `(x:word32) #<< n = (x << n) ‖ (x >>> (32 - n))` by
    (mp_tac (INST_TYPE [alpha |-> ``:32``] rotate_left_shifts) >> simp[]) >>
  PURE_ASM_REWRITE_TAC [fcpTheory.CART_EQ] >>
  rpt conj_tac >> rpt strip_tac >>
  `i < 64` by fs[] >>
  `(0xFFFFFFFFw:word64) ' i ⇔ i < 32` by
    (mp_tac (Q.INST [`n` |-> `2 ** 32 - 1`, `i` |-> `i`]
       (SPEC_ALL (INST_TYPE [alpha |-> ``:64``] word_index))) >>
     PURE_REWRITE_TAC [bitTheory.BIT_EXP_SUB1] >> simp[]) >>
  simp_tac bool_ss [word_and_def, fcpTheory.FCP_BETA] >>
  Cases_on `i < 32` >>
  fs[fcpTheory.FCP_BETA, w2w] >>
  `i < 64 ∧ i + n < 64 ∧ i + (32 - n) < 64 ∧
    i - n < 64 ∧ i - (32 - n) < 64 ∧ i - n < 32 ∧ i - (32 - n) < 32` by
    decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss) [w2w, word_or_def, word_lsl_def, word_lsr_def] >>
  fs[fcpTheory.FCP_BETA, w2w] >> decide_tac
QED

Triviality rotate_count_mask:
  w2n ((ct:word8) && 31w) = w2n ct MOD 32 ∧
  w2n (ct && 63w) = w2n ct MOD 64 ∧
  w2n (31w && ct) = w2n ct MOD 32 ∧
  w2n (63w && ct) = w2n ct MOD 64
Proof
  ONCE_REWRITE_TAC [WORD_AND_COMM] >> Cases_on `ct` >>
  simp[SIMP_RULE (srw_ss()) [] (Q.SPEC `5` WORD_AND_EXP_SUB1),
       SIMP_RULE (srw_ss()) [] (Q.SPEC `6` WORD_AND_EXP_SUB1), w2n_n2w] >>
  `n MOD 32 < 32 ∧ n MOD 64 < 64` by simp[] >>
  simp[LESS_MOD]
QED

Triviality fst_same:
  FST (if cond then (v,f) else (v,g)) = v
Proof
  Cases_on `cond` >> simp[]
QED

Theorem rotate_result_value32:
  FST (rotate_result u f (if left then ROL else ROR) S32 (a && size_mask S32) ct) =
  (w2w (if left then (w2w a:word32) #<< (w2n ct MOD 32)
        else (w2w a:word32) #>> (w2n ct MOD 32)):word64)
Proof
  `a && size_mask S32 = (w2w (w2w a:word32):word64)` by
    (simp[size_mask_def] >> blastLib.BBLAST_TAC) >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  Cases_on `left` >>
  PURE_REWRITE_TAC [rotate_result_def, LET_THM] >> BETA_TAC >>
  PURE_REWRITE_TAC [fst_same] >>
  simp_tac (srw_ss()) [rotate_count_mask, size_bytes_def, size_mask_def] >>
  mp_tac (Q.INST [`x` |-> `w2w (a:word64):word32`, `n` |-> `w2n (ct:word8) MOD 32`]
           rotate32_shifts) >>
  simp[]
QED

Theorem rotate_result_value64:
  FST (rotate_result u f (if left then ROL else ROR) S64 (a && size_mask S64) ct) =
  if left then a #<< (w2n ct MOD 64) else a #>> (w2n ct MOD 64)
Proof
  `size_mask S64 = (UINT_MAXw:word64)` by EVAL_TAC >>
  Cases_on `left` >>
  PURE_REWRITE_TAC [rotate_result_def, LET_THM] >> BETA_TAC >>
  PURE_REWRITE_TAC [fst_same] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th, WORD_AND_CLAUSES]) >>
  simp_tac (srw_ss()) [rotate_count_mask, size_bytes_def] >>
  mp_tac (Q.INST [`x` |-> `a:word64`, `n` |-> `w2n (ct:word8) MOD 64`]
           (INST_TYPE [alpha |-> ``:64``] rotate_right_shifts)) >>
  mp_tac (Q.INST [`x` |-> `a:word64`, `n` |-> `w2n (ct:word8) MOD 64`]
           (INST_TYPE [alpha |-> ``:64``] rotate_left_shifts)) >>
  simp[WORD_AND_CLAUSES]
QED

(* Two- and three-operand IMUL of the size-masked a and b: CF and OF report
   a signed product that does not fit the size; SF, ZF, AF and PF come from
   u. *)
Definition imul_result_def:
  imul_result (u:eflags) sz (a:word64) b =
    let r = (a * b) && size_mask sz;
        overflow = ((sw2sw (sign_extend sz a) * sw2sw (sign_extend sz b) : word128) ≠
                    sw2sw (sign_extend sz r))
    in
      (r, u with <| CF := overflow; OF := overflow |>)
End

(* One-operand MUL and IMUL: the high and low halves, each size-masked, of
   the unsigned or signed double-size product of the size-masked a and b. CF
   and OF report a high half that is not the extension of the low half;
   SF, ZF, AF and PF come from u. *)
Definition mul_wide_def:
  mul_wide (u:eflags) signed sz (a:word64) (b:word64) =
    let p : word128 = if signed then sw2sw (sign_extend sz a) * sw2sw (sign_extend sz b)
                      else w2w a * w2w b;
        lo = (w2w p : word64) && size_mask sz;
        hi = (w2w (p >>> (8 * size_bytes sz)) : word64) && size_mask sz;
        overflow = if signed then p ≠ sw2sw (sign_extend sz lo) else hi ≠ 0w
    in
      (hi, lo, u with <| CF := overflow; OF := overflow |>)
End

(* DIV and IDIV at size sz of the dividend hi:lo (each half size-masked)
   by d: SOME (quotient, remainder), or NONE (#DE) when d is 0 or the
   quotient does not fit the size. IDIV rounds towards 0 and gives the
   remainder the dividend's sign. *)
Definition div_result_def:
  div_result signed sz (hi:word64) (lo:word64) (d:word64) =
    let n = 8 * size_bytes sz;
        a = w2n (hi && size_mask sz) * 2 ** n + w2n (lo && size_mask sz);
        b = w2n (d && size_mask sz)
    in
      if signed then
        let an = (2 ** (2 * n - 1) ≤ a); bn = (2 ** (n - 1) ≤ b);
            am = if an then 2 ** (2 * n) - a else a;
            bm = if bn then 2 ** n - b else b
        in
          if bm = 0 then NONE
          else
            let q = am DIV bm; r = am MOD bm; qn = (an ≠ bn) in
              if (if qn then 2 ** (n - 1) < q else 2 ** (n - 1) ≤ q) then NONE
              else SOME ((if qn then -n2w q else n2w q) && size_mask sz,
                         (if an then -n2w r else n2w r) && size_mask sz)
      else if b = 0 then NONE
      else if 2 ** n ≤ a DIV b then NONE
      else SOME (n2w (a DIV b), n2w (a MOD b))
End

(* Result and flags of SHLD (left) or SHRD of the size-masked d by count,
   masked to 5 bits (6 at 64 bits), shifting in bits of src. A masked count
   of 0 leaves d and the flags f; otherwise AF, and OF after counts above 1,
   come from u. At 16 bits a count above 16 leaves the result undefined;
   execute_with delegates that case to cpu.shld16_over. *)
Definition shift_double_result_def:
  shift_double_result (u:eflags) (f:eflags) left sz (d:word64) (src:word64) (count:word8) =
    let c = w2n (count && (if sz = S64 then 63w else 31w));
        n = 8 * size_bytes sz;
        r = (if left then (d << c) ‖ (src >>> (n - c)) else (d >>> c) ‖ (src << (n - c))) &&
            size_mask sz
    in
      if c = 0 then (d, f)
      else
        (r, <| CF := (if left then word_bit (n - c) d else word_bit (c - 1) d);
               PF := even_parity r;
               AF := u.AF;
               ZF := (r = 0w);
               SF := sign_bit sz r;
               OF := (if c = 1 then sign_bit sz r ≠ sign_bit sz d else u.OF) |>)
End

(* The zero bits of w below its lowest one bit, and above its highest one
   bit, among its low n bits: n for 0. *)
Definition trailing_zeros_def:
  trailing_zeros 0 (w:word64) = 0n ∧
  trailing_zeros (SUC n) w = if word_bit 0 w then 0 else SUC (trailing_zeros n (w >>> 1))
End

Definition leading_zeros_def:
  leading_zeros 0 (w:word64) = 0n ∧
  leading_zeros (SUC n) w = if word_bit n w then 0 else SUC (leading_zeros n w)
End

Triviality word_bit_lsr:
  word_bit i ((w:word64) >>> j) ⇔ word_bit (i + j) w
Proof
  simp[word_bit_thm, word_lsr_def, fcpTheory.FCP_BETA] >>
  Cases_on `i < 64` >> simp[fcpTheory.FCP_BETA] >> decide_tac
QED

Theorem trailing_zeros_index:
  ∀n w. trailing_zeros n w ≤ n ∧
    (∀i. i < trailing_zeros n w ⇒ ¬word_bit i w) ∧
    (trailing_zeros n w < n ⇒ word_bit (trailing_zeros n w) w)
Proof
  Induct >> simp[trailing_zeros_def] >> gen_tac >>
  Cases_on `word_bit 0 w` >> simp[] >>
  first_x_assum (qspec_then `w >>> 1` strip_assume_tac) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `i` >> gs[] >>
      first_x_assum (qspec_then `n'` mp_tac) >>
      gvs[word_bit_lsr, ADD1]) >>
  strip_tac >> first_x_assum drule >> simp[word_bit_lsr, ADD1]
QED

Theorem leading_zeros_index:
  ∀n w. leading_zeros n w ≤ n ∧
    (∀i. i < leading_zeros n w ⇒ ¬word_bit (n - 1 - i) w) ∧
    (leading_zeros n w < n ⇒ word_bit (n - 1 - leading_zeros n w) w)
Proof
  Induct >> simp[leading_zeros_def] >> gen_tac >>
  Cases_on `word_bit n w` >> simp[] >>
  first_x_assum (qspec_then `w` strip_assume_tac) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `i` >> gs[] >>
      first_x_assum (qspec_then `n'` mp_tac) >>
      `n - 1 - n' = n - SUC n'` by decide_tac >> gvs[ADD1]) >>
  strip_tac >> first_x_assum drule >>
  `n - 1 - leading_zeros n w = n - SUC (leading_zeros n w)` by decide_tac >>
  gvs[ADD1]
QED

Theorem popcount_as_bit_count:
  count_bits (dimindex(:64)) w = bit_count w
Proof
  `∀n. n ≤ 64 ⇒ count_bits n w = bit_count_upto n w` by
    (Induct >> simp[count_bits_def, bit_count_upto_0, bit_count_upto_SUC] >>
     strip_tac >> simp[word_bit_thm]) >>
  simp[bit_count_def]
QED

(* On the n-bit source a: TZCNT and LZCNT set CF for a zero source and ZF for a zero result, with
   OF, SF, AF and PF from u; POPCNT sets ZF for a zero source and clears the
   rest. *)
Definition bit_count_result_def:
  bit_count_result (u:eflags) op n (a:word64) =
    case op of
      TZCNT => let r = n2w (trailing_zeros n a) : word64 in
                 (r, u with <| CF := (a = 0w); ZF := (r = 0w) |>)
    | LZCNT => let r = n2w (leading_zeros n a) : word64 in
                 (r, u with <| CF := (a = 0w); ZF := (r = 0w) |>)
    | POPCNT => (n2w (count_bits n a),
                 <| CF := F; PF := F; AF := F; ZF := (a = 0w); SF := F; OF := F |>)
End

(* The flags of ANDN, BZHI, BLSR, BLSI and BLSMSK on a size-sz result r: SF
   and ZF from r, CF as given, OF clear, and AF and PF from u. *)
Definition bmi_flags_def:
  bmi_flags (u:eflags) sz cf (r:word64) =
    <| CF := cf; PF := u.PF; AF := u.AF; ZF := (r = 0w); SF := sign_bit sz r; OF := F |>
End

(* BZHI: the size-masked a with the bits from index n (the low byte of the
   index register) up cleared, and whether n is past the top bit (CF). *)
Definition bzhi_result_def:
  bzhi_result sz (a:word64) (n:word8) =
    if w2n n < 8 * size_bytes sz then (a && ((1w << w2n n) - 1w), F) else (a, T)
End

(* BLSR, BLSI and BLSMSK of a at size sz, and CF. BLSMSK's result is never 0,
   so ZF is clear after it, as the SDM has it. *)
Definition bls_result_def:
  bls_result op sz (a:word64) =
    let a = a && size_mask sz in
      case op of
        BLSR => ((a && (a - 1w)) && size_mask sz, a = 0w)
      | BLSI => ((a && -a) && size_mask sz, a ≠ 0w)
      | BLSMSK => ((a ⊕ (a - 1w)) && size_mask sz, a = 0w)
End

(* PDEP: the low bits of src deposited, lowest first, at the set bits of
   mask, which is consumed from bit 0 up over n bits; PEXT: the bits of src
   at the set bits of mask, gathered into the low bits. *)
Definition pdep_aux_def:
  pdep_aux 0 (src:word64) (mask:word64) = 0w : word64 ∧
  pdep_aux (SUC n) src mask =
    if word_bit 0 mask then (src && 1w) || pdep_aux n (src >>> 1) (mask >>> 1) << 1
    else pdep_aux n src (mask >>> 1) << 1
End

Definition pext_aux_def:
  pext_aux 0 (src:word64) (mask:word64) = 0w : word64 ∧
  pext_aux (SUC n) src mask =
    if word_bit 0 mask then (src && 1w) || pext_aux n (src >>> 1) (mask >>> 1) << 1
    else pext_aux n (src >>> 1) (mask >>> 1)
End

Definition pdep_result_def:
  pdep_result op sz src mask =
    let n = 8 * size_bytes sz in
      case op of PDEP => pdep_aux n src mask | PEXT => pext_aux n src mask
End

(* BEXTR: len bits of src from bit start, where start is the control's
   bits 7:0 and len its bits 15:8; bits past 63 read as 0. *)
Definition bextr_result_def:
  bextr_result (src:word64) (control:word64) =
    let start = w2n ((7 >< 0) control : word8); len = w2n ((15 >< 8) control : word8) in
      (if start < 64 then src >>> start else 0w) &&
      (if len < 64 then (1w << len) - 1w else UINT_MAXw)
End

(* BEXTR's flags: ZF from the result, CF and OF clear, AF, SF and PF from u. *)
Definition bextr_flags_def:
  bextr_flags (u:eflags) (r:word64) =
    <| CF := F; PF := u.PF; AF := u.AF; ZF := (r = 0w); SF := u.SF; OF := F |>
End

Theorem blsmsk_nonzero:
  FST (bls_result BLSMSK sz a) ≠ 0w
Proof
  Cases_on `sz` >> simp[bls_result_def, size_mask_def] >> blastLib.BBLAST_TAC
QED

(* Reflected CRC-32C (Castagnoli): consume the least significant source
   bit first, using the reflected polynomial 0x82F63B78. *)
Definition crc32c_bit_def:
  crc32c_bit (crc:word32) bit =
    (crc >>> 1) ⊕ (if word_bit 0 crc ≠ bit then 0x82F63B78w else 0w)
End

Definition crc32c_bits_def:
  crc32c_bits 0 crc (src:word64) = crc ∧
  crc32c_bits (SUC n) crc src =
    crc32c_bits n (crc32c_bit crc (word_bit 0 src)) (src >>> 1)
End

Definition condition_def:
  condition (cc:word4) f =
    let n = w2n (cc >>> 1);
        base = if n = 0 then f.OF
               else if n = 1 then f.CF
               else if n = 2 then f.ZF
               else if n = 3 then f.CF ∨ f.ZF
               else if n = 4 then f.SF
               else if n = 5 then f.PF
               else if n = 6 then f.SF ≠ f.OF
               else f.ZF ∨ f.SF ≠ f.OF
    in if word_bit 0 cc then ¬base else base
End

Definition address_offset_def[simp]:
  address_offset (Mem b i z d) = Mem b i z d ∧
  address_offset (RipRel d) = RipRel d ∧
  address_offset (Addr32 a) = Addr32 (address_offset a) ∧
  address_offset (Segment seg a) = address_offset a
End

Definition segment_base_def:
  segment_base NONE s = 0w ∧
  segment_base (SOME FS) s = s.fs_base ∧
  segment_base (SOME GS) s = s.gs_base
End

(* The bit-string offset is part of the effective address. *)
Definition add_address_disp_def:
  add_address_disp (Mem b i z d) k = Mem b i z (d + k) ∧
  add_address_disp (RipRel d) k = RipRel (d + k) ∧
  add_address_disp (Addr32 a) k = Addr32 (add_address_disp a k) ∧
  add_address_disp (Segment seg a) k = Segment seg (add_address_disp a k)
End

(* The address of a memory operand of an instruction of len bytes at s.rip. *)
Definition address_of_def:
  address_of ops s len (Mem base index scale disp) =
    (case base of NONE => 0w | SOME b => read_reg ops s b) +
    (case index of NONE => 0w | SOME i => read_reg ops s i << w2n scale) +
    disp ∧
  address_of ops s len (RipRel disp) = s.rip + n2w len + disp ∧
  address_of ops s len (Addr32 a) = address_of ops s len a && 0xFFFFFFFFw ∧
  address_of ops s len (Segment seg a) =
    (if seg = FS then s.fs_base else s.gs_base) + address_of ops s len a
End

(* The size of the address registers: ECX, EBX, ESI and EDI under a 32-bit
   address size (a32), all of RCX, RBX, RSI and RDI otherwise. *)
Definition addr_reg_size_def:
  addr_reg_size a32 = if a32 then S32 else S64
End

Definition read_bytes_def:
  read_bytes ops 0 s a = [] ∧
  read_bytes ops (SUC n) s a = ops.get_byte s.mem a :: read_bytes ops n s (a + 1w)
End

(* The low n bytes of w, least significant first. *)
Definition le_bytes_def:
  le_bytes 0 (w:word64) = [] : word8 list ∧
  le_bytes (SUC n) w = w2w w :: le_bytes n (w >>> 8)
End

(* The low n bytes of w in the opposite order. *)
Definition byte_swap_def:
  byte_swap n (w:word64) = le_word (REVERSE (le_bytes n w))
End

Definition write_bytes_def:
  write_bytes ops [] a s = s ∧
  write_bytes ops (b::bs) a s =
    write_bytes ops bs (a + 1w) (s with mem := ops.put_byte a b s.mem)
End

Datatype:
  access = Read | Write | Execute
End

(* W^X: code is fetched only from readable, executable, non-writable bytes,
   and stores go only to readable, writable, non-executable ones. *)
Definition allowed_def:
  allowed Read p = p.read ∧
  allowed Write p = (p.read ∧ p.write ∧ ¬p.execute) ∧
  allowed Execute p = (p.read ∧ p.execute ∧ ¬p.write)
End

Definition access_ok_def:
  (access_ok ops k 0 s a ⇔ T) ∧
  (access_ok ops k (SUC n) s a ⇔
    allowed k (ops.get_perm s.perms a) ∧ access_ok ops k n s (a + 1w))
End

(* An n-byte little-endian load, NONE if any byte is unreadable. *)
Definition load_def:
  load (ops:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_storage)
    n a (s:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_machine) =
    if access_ok ops Read n s a then SOME (le_word (read_bytes ops n s a)) else NONE
End

(* An n-byte little-endian store. All n bytes are checked before any is
   written, so a store that faults changes nothing. *)
Definition store_def:
  store (ops:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_storage)
    n a (v:word64) (s:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_machine) =
    if access_ok ops Write n s a then Next (write_bytes ops (le_bytes n v) a s)
    else Fault Store
End

(* A 16-byte load and store, as two little-endian 8-byte halves. All 16
   bytes are checked before any is read or written; no alignment is
   required (MOVUPS, MOVDQU). *)
Definition load128_def:
  load128 (ops:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_storage)
    a (s:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_machine) =
    if access_ok ops Read 16 s a then
      SOME ((w2w (le_word (read_bytes ops 8 s (a + 8w))) << 64) ‖
            w2w (le_word (read_bytes ops 8 s a)) : word128)
    else NONE
End

Definition store128_def:
  store128 (ops:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_storage)
    a (v:word128) (s:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_machine) =
    if access_ok ops Write 16 s a then
      Next (write_bytes ops (le_bytes 8 (w2w v) ++ le_bytes 8 (w2w (v >>> 64))) a s)
    else Fault Store
End

Definition load80_def:
  load80 ops a s =
    if access_ok ops Read 10 s a then
      SOME ((w2w (le_word (read_bytes ops 2 s (a + 8w))) << 64) ||
            w2w (le_word (read_bytes ops 8 s a)) : word80)
    else NONE
End

Definition store80_def:
  store80 ops a (v:word80) s =
    if access_ok ops Write 10 s a then
      Next (write_bytes ops (le_bytes 8 (w2w v) ++ le_bytes 2 (w2w (v >>> 64))) a s)
    else Fault Store
End

Definition vex_bytes_def:
  vex_bytes vl = if vl = V128 then 16n else 32n
End

Definition gather_layout_def:
  gather_layout GatherDD128 = (4n,32n,32n) ∧
  gather_layout GatherDQ128 = (2,32,64) ∧
  gather_layout GatherQD128 = (2,64,32) ∧
  gather_layout GatherQQ128 = (2,64,64) ∧
  gather_layout GatherDD256 = (8,32,32) ∧
  gather_layout GatherDQ256 = (4,32,64) ∧
  gather_layout GatherQD256 = (4,64,32) ∧
  gather_layout GatherQQ256 = (4,64,64)
End

Definition gather_address_def:
  gather_address a (index:word64) =
    memory_address a.vaddr32 a.vseg
      (Mem a.vbase NONE 0w (a.vdisp + (index << w2n a.vscale)))
End

Definition gather_load_def:
  gather_load ops s a iw dw (indices:256 word) n =
    let index = w2w (indices >>> (iw * n)) : word64;
        offset = if iw = 32 then sw2sw (w2w index:word32) else index
    in load ops (dw DIV 8) (address_of ops s 0 (gather_address a offset)) s
End

Definition gather_lanes_def:
  gather_lanes dw (dst:256 word) (mask:256 word) [] =
    SOME (0w:256 word) ∧
  gather_lanes dw dst mask (x::xs) =
    case x of
      NONE => NONE
    | SOME (v:word64) =>
        let elem = if word_bit (dw - 1) mask then v
                   else w2w dst && ((1w << dw) - 1w)
        in OPTION_MAP (λout. (out << dw) || w2w elem)
             (gather_lanes dw (dst >>> dw) (mask >>> dw) xs)
End

(* The AMD APM gives an explicit memory-fault-suppression guarantee only
   for EVEX. Require readability even when a participating VEX lane is masked off. *)
Definition read_gather_def:
  read_gather ops s shape a dst mask =
    let (n,iw,dw) = gather_layout shape;
        vec = λr. (w2w (read_ymmh ops s r) << 128) || w2w (read_xmm ops s r)
    in gather_lanes dw (vec dst) (vec mask)
         (GENLIST (λi. gather_load ops s a iw dw (vec a.vindex) i) n)
End

(* Read an unaligned memory operand of its encoded width. *)
Definition read_vex_vec_def:
  read_vex_vec ops s len bytes (RmReg r) =
    Next (read_xmm ops s r, if bytes = 32 then read_ymmh ops s r else 0w) ∧
  read_vex_vec ops s len bytes (RmHigh _) = Fault Unsupported ∧
  read_vex_vec ops s len bytes (RmMem a) =
    let addr = address_of ops s len a in
      if bytes ≤ 8 then
        (case load ops bytes addr s of
           NONE => Fault Load
         | SOME lo => Next (w2w lo, 0w))
      else
        case load128 ops addr s of
          NONE => Fault Load
        | SOME lo =>
            if bytes = 32 then
              (case load128 ops (addr + 16w) s of
                 NONE => Fault Load
               | SOME hi => Next (lo, hi))
            else Next (lo, 0w)
End

Definition store_vex_vec_def:
  store_vex_vec ops vl a lo hi s =
    case store128 ops a lo s of
      Fault f => Fault f
    | Next t => if vl = V128 then Next t else store128 ops (a + 16w) hi t
End

Definition vex_aligned_def:
  vex_aligned vl (addr:word64) ⇔ addr && n2w (vex_bytes vl - 1) = 0w
End

Definition vex_pbinop_bytes_def:
  vex_pbinop_bytes vl op =
    if vex_widen op then (if vl = V128 then 1 else 2) * pbinop_bytes op
    else if op = MOVQ then 8
    else if op = MOVDDUP ∧ vl = V128 then 8
    else if op = PSLLW ∨ op = PSLLD ∨ op = PSLLQ ∨ op = PSRLW ∨ op = PSRLD ∨ op = PSRLQ ∨
            op = PSRAW ∨ op = PSRAD then 16
    else vex_bytes vl
End

Definition vex_pbinop_high_def:
  vex_pbinop_high op (lo:word128) hi =
    if vex_widen op then lo >>> (8 * pbinop_bytes op)
    else if vex_pbinop_bytes V256 op = 16 then lo
    else hi
End

Definition vex_high_imm_def:
  vex_high_imm op (imm:word8) =
    if op = MPSADBW then imm >>> 3
    else if op = BLENDPS then imm >>> 4
    else if op = BLENDPD ∨ op = SHUFPD then imm >>> 2
    else imm
End

Definition vex_imm_src_def:
  vex_imm_src op src (imm:word8) =
    case src of RmMem _ => if op = INSERTPS then imm && 0x3Fw else imm | _ => imm
End

Definition blend_mask_def:
  blend_mask sz m =
    if sz = S8 then m else lanewise LaneGt (8 * size_bytes sz) (16 DIV size_bytes sz) 0w m
End

Definition vperm2_half_def:
  vperm2_half (imm:word8) (alo:word128) ahi blo bhi =
    if word_bit 3 imm then 0w
    else if word_bit 1 imm then (if word_bit 0 imm then bhi else blo)
    else if word_bit 0 imm then ahi else alo
End

Definition vperm_lane_def:
  vperm_lane w i lo hi =
    if i < 128 DIV w then lane w i lo else lane w (i - 128 DIV w) hi
End

Definition vperm32_half_def:
  vperm32_half 0 (ctl:word128) lo hi = 0w ∧
  vperm32_half (SUC n) ctl lo hi =
    vperm32_half n ctl lo hi ‖
    (vperm_lane 32 (w2n (lane32 n ctl) MOD 8) lo hi << (32 * n))
End

Definition vperm64_half_def:
  vperm64_half (imm:word8) lo hi =
    lanes64 (w2w (vperm_lane 64 (w2n ((1 >< 0) imm : word2)) lo hi))
            (w2w (vperm_lane 64 (w2n ((3 >< 2) imm : word2)) lo hi))
End

Definition vpermil_lanes_def:
  vpermil_lanes width 0 (src:word128) (ctl:word128) = 0w ∧
  vpermil_lanes width (SUC n) src ctl =
    let w = if width = PermilD then 32 else 64;
        sel = lane w n ctl;
        i = if width = PermilD then w2n sel MOD 4 else if word_bit 1 sel then 1 else 0
    in
      vpermil_lanes width n src ctl ‖ (lane w i src << (w * n))
End

Definition vpermil_half_def:
  vpermil_half width src ctl =
    vpermil_lanes width (if width = PermilD then 4 else 2) src ctl
End

Definition vpermil_imm_half_def:
  vpermil_imm_half width high src (imm:word8) =
    if width = PermilD then pshufd src imm
    else
      let ctl = if high then imm >>> 2 else imm in
        lanes64 (lane64 (if word_bit 0 ctl then 1 else 0) src)
                (lane64 (if word_bit 1 ctl then 1 else 0) src)
End

Definition broadcast_bytes_def:
  broadcast_bytes BroadcastB = 1n ∧ broadcast_bytes BroadcastW = 2 ∧
  broadcast_bytes BroadcastD = 4 ∧ broadcast_bytes BroadcastQ = 8
End

Definition broadcast_lanes_def:
  broadcast_lanes w 0 (x:word128) = 0w ∧
  broadcast_lanes w (SUC n) x =
    broadcast_lanes w n x ‖ (x << (w * n))
End

Definition broadcast_half_def:
  broadcast_half width src =
    let bytes = broadcast_bytes width; w = 8 * bytes in
      broadcast_lanes w (16 DIV bytes) (lane w 0 src)
End

Definition vshift_lanes_def:
  vshift_lanes sh w 0 (src:word128) (ctl:word128) = 0w ∧
  vshift_lanes sh w (SUC n) src ctl =
    vshift_lanes sh w n src ctl ‖
    ((lane_shift sh w (lane w n src) (w2n (lane w n ctl)) && lane_mask w) << (w * n))
End

Definition vshift_half_def:
  vshift_half op src ctl =
    let (sh, w) = case op of ShlvD => (SHL, 32n) | ShlvQ => (SHL, 64)
                 | ShrvD => (SHR, 32) | ShrvQ => (SHR, 64) | SarvD => (SAR, 32)
    in
      vshift_lanes sh w (128 DIV w) src ctl
End

Definition movmsk_half_def:
  movmsk_half sz v =
    if sz = S8 then byte_signs 16 v
    else lane_signs (8 * size_bytes sz) (16 DIV size_bytes sz) v
End

Definition vptest_flags_def:
  vptest_flags vl alo ahi blo bhi =
    let lo = ptest_flags alo blo; hi = ptest_flags ahi bhi in
      lo with <| CF := (lo.CF ∧ (vl = V128 ∨ hi.CF));
                 ZF := (lo.ZF ∧ (vl = V128 ∨ hi.ZF)) |>
End

Definition vtest_flags_def:
  vtest_flags vl width alo ahi blo bhi =
    let mask = if width = TestD then 0x80000000800000008000000080000000w
               else 0x80000000000000008000000000000000w in
      vptest_flags vl (alo && mask) (ahi && mask) (blo && mask) (bhi && mask)
End

Definition vmask_merge_def:
  vmask_merge width old src mask =
    pblendvb 16 old src (blend_mask (if width = MaskD then S32 else S64) mask)
End

(* A register or a legacy SIMD memory operand that requires alignment. *)
Definition read_aligned_xmm_def:
  read_aligned_xmm ops s len (RmReg r) = Next (read_xmm ops s r) ∧
  read_aligned_xmm ops s len (RmHigh r) = Fault Unsupported ∧
  read_aligned_xmm ops s len (RmMem a) =
    let addr = address_of ops s len a in
      if addr && 15w ≠ 0w then Fault Alignment
      else case load128 ops addr s of
             NONE => Fault Load
           | SOME value => Next value
End

Definition read_sha_xmm_def:
  read_sha_xmm ops cpu op s len (RmReg r) = Next (read_xmm ops s r) ∧
  read_sha_xmm ops cpu op s len (RmHigh r) = Fault Unsupported ∧
  read_sha_xmm ops cpu op s len (RmMem a) =
    let addr = address_of ops s len a in
      if addr && 15w = 0w ∨ cpu.sha_unaligned op = SOME T then
        (case load128 ops addr s of NONE => Fault Load | SOME value => Next value)
      else if cpu.sha_unaligned op = SOME F then Fault Alignment
      else Fault Unsupported
End

(* A Pbinop source: a register, an aligned 16-byte memory operand, or an
   n-byte memory operand (n < 16, no alignment) zero-extended. *)
Definition read_vec_def:
  read_vec ops s len n src =
    case src of
      RmMem a =>
        if n < 16 then
          (case load ops n (address_of ops s len a) s of
             NONE => Fault Load
           | SOME v => Next (w2w v : word128))
        else read_aligned_xmm ops s len src
    | _ => read_aligned_xmm ops s len src
End

(* MASKMOVDQU: the bytes of v whose byte of m has its top bit set, stored
   at a. The model requires all 16 bytes to be writable, a conservative
   choice: it faults wherever a CPU might, though a CPU may skip the
   unselected bytes. Writing those back unchanged is then the same. *)
Definition maskmov_def:
  maskmov ops a (v:word128) (m:word128) s =
    case load128 ops a s of
      NONE => Fault Store
    | SOME old => store128 ops a (pblendvb 16 old v m) s
End

Definition write_masked_bytes_def:
  write_masked_bytes ops 0 a (v:word128) (m:word128) s = s ∧
  write_masked_bytes ops (SUC n) a v m s =
    write_masked_bytes ops n (a + 1w) (v >>> 8) (m >>> 8)
      (if word_bit 7 m then write_bytes ops [w2w v] a s else s)
End

(* A size-sz value v written to register r: 8- and 16-bit writes keep the
   other bits, 32-bit writes clear the upper half. *)
Definition write_sized_def:
  write_sized ops sz r v s = write_reg ops r (merge_reg sz (read_reg ops s r) v) s
End

Definition read_operand_def:
  read_operand ops sz s len (RmReg r) = SOME (read_reg ops s r && size_mask sz) ∧
  read_operand ops sz s len (RmHigh r) = SOME ((read_reg ops s (w2w r) >>> 8) && 0xFFw) ∧
  read_operand ops sz s len (RmMem a) = load ops (size_bytes sz) (address_of ops s len a) s
End

Definition write_operand_def:
  write_operand ops sz s len (RmReg r) v = Next (write_sized ops sz r v s) ∧
  write_operand ops sz s len (RmHigh r) v =
    Next (write_reg ops (w2w r)
            ((read_reg ops s (w2w r) && ¬0xFF00w) ‖ ((v && 0xFFw) << 8)) s) ∧
  write_operand ops sz s len (RmMem a) v =
    store ops (size_bytes sz) (address_of ops s len a) v s
End

Definition next_rip_def:
  next_rip len (Next s) = Next (s with rip := s.rip + n2w len) ∧
  next_rip len (Fault f) = Fault f
End

(* Push the low size-sz bytes of v. *)
Definition push_def:
  push ops sz (v:word64) s =
    let sp = read_reg ops s 4w - n2w (size_bytes sz) in
      case store ops (size_bytes sz) sp v s of
        Next t => Next (write_reg ops 4w sp t)
      | Fault f => Fault f
End

(* ENTER's copies of k enclosing frame pointers, read downwards from fp. *)
Definition enter_frames_def:
  enter_frames ops sz 0 (fp:word64) s = Next s ∧
  enter_frames ops sz (SUC k) fp s =
    let fp' = fp - n2w (size_bytes sz) in
      case load ops (size_bytes sz) fp' s of
        NONE => Fault Load
      | SOME v =>
          case push ops sz v s of
            Next t => enter_frames ops sz k fp' t
          | Fault f => Fault f
End

(* RFLAGS as PUSHF stores it: the status flags, DF, the reserved bit 1 and
   IF, which is always set in user mode. *)
Definition flags_word_def:
  flags_word f df : word64 =
    (if f.CF then 1w else 0w) ‖ 2w ‖ (if f.PF then 4w else 0w) ‖
    (if f.AF then 0x10w else 0w) ‖ (if f.ZF then 0x40w else 0w) ‖
    (if f.SF then 0x80w else 0w) ‖ 0x200w ‖ (if df then 0x400w else 0w) ‖
    (if f.OF then 0x800w else 0w)
End

Definition word_flags_def:
  word_flags (v:word64) =
    <| CF := word_bit 0 v; PF := word_bit 2 v; AF := word_bit 4 v;
       ZF := word_bit 6 v; SF := word_bit 7 v; OF := word_bit 11 v |>
End

(* One iteration of a string instruction, without moving RIP. RSI and RDI
   (ESI and EDI under a 32-bit address size, written zero-extended) step by
   the operand size, down when DF is set. *)
Definition string_step_def:
  string_step ops u op sz a32 seg s =
    let n = size_bytes sz;
        d = (if s.df then -n2w n else n2w n);
        asz = addr_reg_size a32;
        si = read_reg ops s 6w && size_mask asz; di = read_reg ops s 7w && size_mask asz;
        src = segment_base seg s + si
    in
      case op of
        MOVS =>
          (case load ops n src s of
             NONE => Fault Load
           | SOME v =>
               case store ops n di v s of
                 Next t => Next (write_sized ops asz 7w (di + d) (write_sized ops asz 6w (si + d) t))
               | Fault f => Fault f)
      | CMPS =>
          (case load ops n src s of
             NONE => Fault Load
           | SOME a =>
               case load ops n di s of
                 NONE => Fault Load
               | SOME b =>
                   Next (write_sized ops asz 7w (di + d) (write_sized ops asz 6w (si + d) s)
                         with flags := SND (binop_result u F sz CMP a b)))
      | STOS =>
          (case store ops n di (read_reg ops s 0w) s of
             Next t => Next (write_sized ops asz 7w (di + d) t)
           | Fault f => Fault f)
      | LODS =>
          (case load ops n src s of
             NONE => Fault Load
           | SOME v => Next (write_sized ops asz 6w (si + d) (write_sized ops sz 0w v s)))
      | SCAS =>
          (case load ops n di s of
             NONE => Fault Load
           | SOME b =>
               Next (write_sized ops asz 7w (di + d) s
                     with flags := SND (binop_result u F sz CMP (read_reg ops s 0w && size_mask sz) b)))
End

(* The byte address of the operand-size unit holding bit offset off of a bit
   string in memory, relative to its base. *)
Definition bit_base_def:
  bit_base sz (off:word64) = (sign_extend sz off >> 3) && ¬(n2w (size_bytes sz) - 1w)
End

Definition bt_result_def:
  bt_result op (a:word64) i =
    let m = (1w:word64) << i in
      case op of BT => a | BTS => a ‖ m | BTR => a && ¬m | BTC => a ⊕ m
End

Definition fp_daz_def:
  fp_daz (mxcsr:word32) subnormal (x:'a word) =
    if word_bit 6 mxcsr ∧ subnormal then x && INT_MINw else x
End

Definition fp_order_def:
  fp_order signalling a b =
    let order = float_compare a b;
        flags = if order = UN then
                  if signalling ∨ float_is_signalling a ∨ float_is_signalling b
                  then 1w else 0w
                else if float_is_subnormal a ∨ float_is_subnormal b then 2w else 0w
    in (order, flags:word32)
End

Definition fp_operands_def:
  fp_operands wide mxcsr signalling (x:word64) (y:word64) =
    if wide then
      let a = fp_daz mxcsr (float_is_subnormal (fp64_to_float x)) x;
          b = fp_daz mxcsr (float_is_subnormal (fp64_to_float y)) y;
          (order, flags) = fp_order signalling (fp64_to_float a) (fp64_to_float b)
      in (order, flags, a, b)
    else
      let a = fp_daz mxcsr (float_is_subnormal (fp32_to_float (w2w x))) (w2w x);
          b = fp_daz mxcsr (float_is_subnormal (fp32_to_float (w2w y))) (w2w y);
          (order, flags) = fp_order signalling (fp32_to_float a) (fp32_to_float b)
      in (order, flags, w2w a, w2w b)
End

Definition fp_relation_def:
  fp_relation (imm:word8) order ⇔
    let p = imm && 15w in
      if p = 0w then order = EQ
      else if p = 1w then order = LT
      else if p = 2w then order = LT ∨ order = EQ
      else if p = 3w then order = UN
      else if p = 4w then order ≠ EQ
      else if p = 5w then order ≠ LT
      else if p = 6w then order ≠ LT ∧ order ≠ EQ
      else if p = 7w then order ≠ UN
      else if p = 8w then order = EQ ∨ order = UN
      else if p = 9w then order = LT ∨ order = UN
      else if p = 10w then order ≠ GT
      else if p = 11w then F
      else if p = 12w then order = LT ∨ order = GT
      else if p = 13w then order = EQ ∨ order = GT
      else if p = 14w then order = GT
      else T
End

(* Bit 4 switches between the quiet and signalling versions of each predicate. *)
Definition fp_cmp_signalling_def:
  fp_cmp_signalling (imm:word8) ⇔
    let p = imm && 7w in
      word_bit 4 imm ≠ (p = 1w ∨ p = 2w ∨ p = 5w ∨ p = 6w)
End

Definition fp_lane_def:
  fp_lane wide op mxcsr x y =
    let signalling = (case op of FpCmp imm => fp_cmp_signalling imm | _ => T);
        (order, flags, a, b) = fp_operands wide mxcsr signalling x y;
        result = case op of
                   FpMin => if order = LT then a else b
                 | FpMax => if order = GT then a else b
                 | FpCmp imm => if fp_relation imm order then -1w else 0w
    in (result, flags)
End

Definition fp_lanes_def:
  fp_lanes 0 wide op mxcsr a b = (a, 0w) ∧
  fp_lanes (SUC n) wide op mxcsr a b =
    let bits = if wide then 64 else 32;
        (result, flags) = fp_lanes n wide op mxcsr a b;
        (v, raised) = fp_lane wide op mxcsr (w2w (lane bits n a)) (w2w (lane bits n b))
    in (insert_lane bits n result (w2w v), flags ‖ raised)
End

Definition fp_masked_def:
  fp_masked (mxcsr:word32) ⇔ mxcsr && 0x1F80w = 0x1F80w
End

Definition fp_rounding_def:
  fp_rounding (mxcsr:word32) =
    if word_bit 14 mxcsr then
      if word_bit 13 mxcsr then roundTowardZero else roundTowardPositive
    else if word_bit 13 mxcsr then roundTowardNegative else roundTiesToEven
End

Definition sd_daz_def:
  sd_daz mxcsr w =
    fp_daz mxcsr (f64_is_subnormal w) w
End

Definition sd_arithmetic_def:
  sd_arithmetic op m a b =
    let ai = f64_is_inf a; bi = f64_is_inf b;
        az = f64_is_zero a; bz = f64_is_zero b;
        negative = (f64_sign a ≠ f64_sign b);
        signed_inf = f64_with_sign negative f64_inf;
        invalid = (clear_flags with InvalidOp := T, 0xFFF8000000000000w)
    in
      case op of
        SqrtSD =>
          if bz then (clear_flags, b)
          else if f64_sign b then invalid
          else if bi then (clear_flags, b)
          else f64_sqrt_positive m b
      | MulSD =>
          if ai ∧ bz ∨ az ∧ bi then invalid
          else if ai ∨ bi then (clear_flags, signed_inf)
          else f64_mul_finite m a b
      | DivSD =>
          if ai ∧ bi ∨ az ∧ bz then invalid
          else if ai then (clear_flags, signed_inf)
          else if bi then (clear_flags, f64_with_sign negative 0w)
          else if bz then (clear_flags with DivideByZero := T, signed_inf)
          else f64_div_finite m a b
      | _ =>
          let b = if op = SubSD then b ⊕ 0x8000000000000000w else b in
            if ai ∧ bi ∧ f64_sign a ≠ f64_sign b then invalid
            else if ai then (clear_flags, a)
            else if bi then (clear_flags, b)
            else f64_add_finite m a b
End

Triviality sd_operand_value:
  ¬f64_is_nan w ⇒
  (f64_is_finite w ⇔ ¬f64_is_inf w) ∧
  (f64_is_inf w ⇒ ¬f64_is_zero w) ∧
  float_value (fp64_to_float w) =
    (if f64_is_inf w then Infinity else Float (float_to_real (fp64_to_float w))) ∧
  (f64_is_finite w ⇒ (float_to_real (fp64_to_float w) = 0 ⇔ f64_is_zero w))
Proof
  simp[f64_decode_classification, float_is_nan_def, float_is_infinite_def,
       float_is_finite_thm, float_is_zero_float_value_EQ0] >>
  Cases_on `float_value (fp64_to_float w)` >>
  gvs[float_is_finite_thm] >>
  `float_is_finite (fp64_to_float w)` by simp[float_is_finite_thm] >>
  drule float_is_finite_float_value >> simp[]
QED

Triviality sd_operand_special:
  (f64_is_inf w ⇒
    fp64_to_float w =
      if f64_sign w then float_minus_infinity (:52 # 11) else float_plus_infinity (:52 # 11)) ∧
  (f64_is_zero w ⇒
    fp64_to_float w =
      if f64_sign w then float_minus_zero (:52 # 11) else float_plus_zero (:52 # 11))
Proof
  simp[f64_decode_classification, float_sets] >>
  Cases_on `f64_sign w` >> rw[] >>
  qpat_x_assum `fp64_to_float w = _`
    (mp_tac o AP_TERM ``λf:(52,11) float. f.Sign``) >>
  simp[f64_decode_sign]
QED

Triviality fp_round_flags:
  ¬(FST (float_round_with_flags m s r : flags # ('t,'w) float)).InvalidOp
Proof
  simp[float_round_with_flags_def, clear_flags_def]
QED

Triviality fp_round_zero:
  float_round_with_flags m F 0 =
    (clear_flags, float_plus_zero (:'t # 'w))
Proof
  simp[float_round_with_flags_def, float_round_def, float_is_zero_to_real,
       clear_flags_def, realTheory.REAL_LT_DIV, realTheory.REAL_NOT_LE]
QED

Overload sd_default_nan[local] =
  ``λ(p:flags # (52,11) float).
      if (FST p).InvalidOp then (FST p, fp64_to_float 0xFFF8000000000000w) else p``

Theorem sd_arithmetic_correct:
  ¬f64_is_nan a ∧ ¬f64_is_nan b ⇒
  (I ## fp64_to_float) (sd_arithmetic op m a b) =
    sd_default_nan
      (case op of
         AddSD => float_add m (fp64_to_float a) (fp64_to_float b)
       | SubSD => float_sub m (fp64_to_float a) (fp64_to_float b)
       | MulSD => float_mul m (fp64_to_float a) (fp64_to_float b)
       | DivSD => float_div m (fp64_to_float a) (fp64_to_float b)
       | SqrtSD => float_sqrt m (fp64_to_float b))
Proof
  strip_tac >>
  imp_res_tac sd_operand_value >>
  `((fp64_to_float a).Sign = (fp64_to_float b).Sign ⇔ f64_sign a = f64_sign b)` by
    (Cases_on `f64_sign a` >> Cases_on `f64_sign b` >> simp[f64_decode_sign]) >>
  Cases_on `op` >> simp[sd_arithmetic_def]
  >- (Cases_on `f64_is_inf a` >> Cases_on `f64_is_inf b` >>
      gvs[f64_add_finite_correct, float_add_def, fp_round_flags,
          invalidop_flags_def, clear_flags_def] >>
      Cases_on `f64_sign a = f64_sign b` >> simp[])
  >- (Cases_on `f64_is_inf a` >> Cases_on `f64_is_inf b` >>
      gvs[f64_sub_finite_correct, float_sub_def, f64_decode_flip_sign, fp_round_flags,
          invalidop_flags_def, clear_flags_def] >>
      Cases_on `f64_sign a` >> Cases_on `f64_sign b` >> simp[])
  >- (Cases_on `f64_is_inf a` >> Cases_on `f64_is_inf b` >>
      gvs[f64_mul_finite_correct, float_mul_def, fp_round_flags, f64_inf_def,
          f64_decode_specials, invalidop_flags_def, clear_flags_def] >>
      Cases_on `f64_is_zero a` >> Cases_on `f64_is_zero b` >>
      Cases_on `f64_sign a = f64_sign b` >> gvs[f64_decode_specials])
  >- (Cases_on `f64_is_inf a` >> Cases_on `f64_is_inf b` >>
      Cases_on `f64_is_zero b` >>
      gvs[f64_div_finite_correct, float_div_def, fp_round_flags, f64_inf_def,
          f64_decode_specials, invalidop_flags_def, dividezero_flags_def, clear_flags_def] >>
      Cases_on `f64_is_zero a` >>
      Cases_on `f64_sign a = f64_sign b` >> gvs[f64_decode_specials]) >>
  Cases_on `f64_is_zero b` >> Cases_on `f64_sign b` >> Cases_on `f64_is_inf b` >>
  gvs[f64_sqrt_positive_correct, float_sqrt_def, f64_decode_sign, sd_operand_special,
      fp_round_flags, fp_round_zero, invalidop_flags_def, clear_flags_def, realTheory.SQRT_0] >>
  Cases_on `fp64_to_float b = float_minus_zero (:52 # 11)` >> gvs[]
QED

Definition ss_daz_def:
  ss_daz mxcsr w =
    fp_daz mxcsr (f32_is_subnormal w) w
End

Definition ss_arithmetic_def:
  ss_arithmetic op m a b =
    let ai = f32_is_inf a; bi = f32_is_inf b;
        az = f32_is_zero a; bz = f32_is_zero b;
        negative = (f32_sign a ≠ f32_sign b);
        signed_inf = f32_with_sign negative f32_inf;
        invalid = (clear_flags with InvalidOp := T, 0xFFC00000w)
    in
      case op of
        SqrtSD =>
          if bz then (clear_flags, b)
          else if f32_sign b then invalid
          else if bi then (clear_flags, b)
          else f32_sqrt_positive m b
      | MulSD =>
          if ai ∧ bz ∨ az ∧ bi then invalid
          else if ai ∨ bi then (clear_flags, signed_inf)
          else f32_mul_finite m a b
      | DivSD =>
          if ai ∧ bi ∨ az ∧ bz then invalid
          else if ai then (clear_flags, signed_inf)
          else if bi then (clear_flags, f32_with_sign negative 0w)
          else if bz then (clear_flags with DivideByZero := T, signed_inf)
          else f32_div_finite m a b
      | _ =>
          let b = if op = SubSD then b ⊕ 0x80000000w else b in
            if ai ∧ bi ∧ f32_sign a ≠ f32_sign b then invalid
            else if ai then (clear_flags, a)
            else if bi then (clear_flags, b)
            else f32_add_finite m a b
End

Triviality ss_operand_value:
  ¬f32_is_nan w ⇒
  (f32_is_finite w ⇔ ¬f32_is_inf w) ∧
  (f32_is_inf w ⇒ ¬f32_is_zero w) ∧
  float_value (fp32_to_float w) =
    (if f32_is_inf w then Infinity else Float (float_to_real (fp32_to_float w))) ∧
  (f32_is_finite w ⇒ (float_to_real (fp32_to_float w) = 0 ⇔ f32_is_zero w))
Proof
  simp[f32_decode_classification, float_is_nan_def, float_is_infinite_def,
       float_is_finite_thm, float_is_zero_float_value_EQ0] >>
  Cases_on `float_value (fp32_to_float w)` >>
  gvs[float_is_finite_thm] >>
  `float_is_finite (fp32_to_float w)` by simp[float_is_finite_thm] >>
  drule float_is_finite_float_value >> simp[]
QED

Triviality ss_operand_special:
  (f32_is_inf w ⇒
    fp32_to_float w =
      if f32_sign w then float_minus_infinity (:23 # 8) else float_plus_infinity (:23 # 8)) ∧
  (f32_is_zero w ⇒
    fp32_to_float w =
      if f32_sign w then float_minus_zero (:23 # 8) else float_plus_zero (:23 # 8))
Proof
  simp[f32_decode_classification, float_sets] >>
  Cases_on `f32_sign w` >> rw[] >>
  qpat_x_assum `fp32_to_float w = _`
    (mp_tac o AP_TERM ``λf:(23,8) float. f.Sign``) >>
  simp[f32_decode_sign]
QED

Overload ss_default_nan[local] =
  ``λ(p:flags # (23,8) float).
      if (FST p).InvalidOp then (FST p, fp32_to_float 0xFFC00000w) else p``

Theorem ss_arithmetic_correct:
  ¬f32_is_nan a ∧ ¬f32_is_nan b ⇒
  (I ## fp32_to_float) (ss_arithmetic op m a b) =
    ss_default_nan
      (case op of
         AddSD => float_add m (fp32_to_float a) (fp32_to_float b)
       | SubSD => float_sub m (fp32_to_float a) (fp32_to_float b)
       | MulSD => float_mul m (fp32_to_float a) (fp32_to_float b)
       | DivSD => float_div m (fp32_to_float a) (fp32_to_float b)
       | SqrtSD => float_sqrt m (fp32_to_float b))
Proof
  strip_tac >>
  imp_res_tac ss_operand_value >>
  `((fp32_to_float a).Sign = (fp32_to_float b).Sign ⇔ f32_sign a = f32_sign b)` by
    (Cases_on `f32_sign a` >> Cases_on `f32_sign b` >> simp[f32_decode_sign]) >>
  Cases_on `op` >> simp[ss_arithmetic_def]
  >- (Cases_on `f32_is_inf a` >> Cases_on `f32_is_inf b` >>
      gvs[f32_add_finite_correct, float_add_def, fp_round_flags,
          invalidop_flags_def, clear_flags_def] >>
      Cases_on `f32_sign a = f32_sign b` >> simp[])
  >- (Cases_on `f32_is_inf a` >> Cases_on `f32_is_inf b` >>
      gvs[f32_sub_finite_correct, float_sub_def, f32_decode_flip_sign, fp_round_flags,
          invalidop_flags_def, clear_flags_def] >>
      Cases_on `f32_sign a` >> Cases_on `f32_sign b` >> simp[])
  >- (Cases_on `f32_is_inf a` >> Cases_on `f32_is_inf b` >>
      gvs[f32_mul_finite_correct, float_mul_def, fp_round_flags, f32_inf_def,
          f32_decode_specials, invalidop_flags_def, clear_flags_def] >>
      Cases_on `f32_is_zero a` >> Cases_on `f32_is_zero b` >>
      Cases_on `f32_sign a = f32_sign b` >> gvs[f32_decode_specials])
  >- (Cases_on `f32_is_inf a` >> Cases_on `f32_is_inf b` >>
      Cases_on `f32_is_zero b` >>
      gvs[f32_div_finite_correct, float_div_def, fp_round_flags, f32_inf_def,
          f32_decode_specials, invalidop_flags_def, dividezero_flags_def, clear_flags_def] >>
      Cases_on `f32_is_zero a` >>
      Cases_on `f32_sign a = f32_sign b` >> gvs[f32_decode_specials]) >>
  Cases_on `f32_is_zero b` >> Cases_on `f32_sign b` >> Cases_on `f32_is_inf b` >>
  gvs[f32_sqrt_positive_correct, float_sqrt_def, f32_decode_sign, ss_operand_special,
      fp_round_flags, fp_round_zero, invalidop_flags_def, clear_flags_def, realTheory.SQRT_0] >>
  Cases_on `fp32_to_float b = float_minus_zero (:23 # 8)` >> gvs[]
QED

Definition fp_exception_bits_def:
  fp_exception_bits (ieee:flags) denormal flush : word32 =
    (if ieee.InvalidOp then 1w else 0w) ‖
    (if denormal then 2w else 0w) ‖
    (if ieee.DivideByZero then 4w else 0w) ‖
    (if ieee.Overflow then 8w else 0w) ‖
    (if ieee.Underflow_AfterRounding ∨ flush then 16w else 0w) ‖
    (if ieee.Precision ∨ flush then 32w else 0w)
End

Definition sd_lane_def:
  sd_lane op mxcsr a b =
    let a = if op = SqrtSD then 0w else sd_daz mxcsr a;
        b = sd_daz mxcsr b
    in
      if f64_is_nan a ∨ f64_is_nan b then
        ((if f64_is_nan a then a else b) ‖ 0x0008000000000000w,
         if f64_is_signalling a ∨ f64_is_signalling b
         then 1w else 0w)
      else
        let (ieee, w) = sd_arithmetic op (fp_rounding mxcsr) a b;
            de = (¬ieee.InvalidOp ∧ ¬ieee.DivideByZero ∧
                  (f64_is_subnormal a ∨ f64_is_subnormal b));
            flush = (word_bit 15 mxcsr ∧ (ieee.Underflow_AfterRounding ∨
                     ¬ieee.Precision ∧ f64_is_subnormal w))
        in (if flush then w && 0x8000000000000000w else w,
            fp_exception_bits ieee de flush)
End

Definition ss_lane_def:
  ss_lane op mxcsr a b =
    let a = if op = SqrtSD then 0w else ss_daz mxcsr a;
        b = ss_daz mxcsr b
    in
      if f32_is_nan a ∨ f32_is_nan b then
        ((if f32_is_nan a then a else b) ‖ 0x00400000w,
         if f32_is_signalling a ∨ f32_is_signalling b
         then 1w else 0w)
      else
        let (ieee, w) = ss_arithmetic op (fp_rounding mxcsr) a b;
            de = (¬ieee.InvalidOp ∧ ¬ieee.DivideByZero ∧
                  (f32_is_subnormal a ∨ f32_is_subnormal b));
            flush = (word_bit 15 mxcsr ∧ (ieee.Underflow_AfterRounding ∨
                     ¬ieee.Precision ∧ f32_is_subnormal w))
        in (if flush then w && 0x80000000w else w,
            fp_exception_bits ieee de flush)
End

Definition fp_float_sign_mask_def:
  fp_float_sign_mask wide : word64 = if wide then 0x8000000000000000w else 0x80000000w
End

Definition fp_float_nan_def:
  fp_float_nan wide (w:word64) ⇔ if wide then f64_is_nan w else f32_is_nan (w2w w)
End

Definition fp_float_signalling_def:
  fp_float_signalling wide (w:word64) ⇔
    if wide then f64_is_signalling w else f32_is_signalling (w2w w)
End

Definition fp_float_quiet_def:
  fp_float_quiet wide (w:word64) =
    w ‖ if wide then 0x0008000000000000w else 0x00400000w
End

Definition fp_arith_lane_def:
  fp_arith_lane wide op mxcsr (a:word64) b =
    if wide then sd_lane op mxcsr a b
    else let (w, flags) = ss_lane op mxcsr (w2w a) (w2w b) in (w2w w, flags)
End

Definition fp_float_daz_def:
  fp_float_daz wide mxcsr (w:word64) =
    if wide then sd_daz mxcsr w else w2w (ss_daz mxcsr (w2w w))
End

Definition fp_float_inf_def:
  fp_float_inf wide (w:word64) ⇔ if wide then f64_is_inf w else f32_is_inf (w2w w)
End

Definition fp_float_zero_def:
  fp_float_zero wide (w:word64) ⇔ if wide then f64_is_zero w else f32_is_zero (w2w w)
End

Definition fp_float_subnormal_def:
  fp_float_subnormal wide (w:word64) ⇔
    if wide then f64_is_subnormal w else f32_is_subnormal (w2w w)
End

Definition fp_fma_arithmetic_def:
  fp_fma_arithmetic wide mode (a:word64) b c =
    let ai = fp_float_inf wide a; bi = fp_float_inf wide b; ci = fp_float_inf wide c;
        mask = fp_float_sign_mask wide;
        sign = (a ⊕ b) && mask;
        invalid = (clear_flags with InvalidOp := T,
                   if wide then 0xFFF8000000000000w else 0xFFC00000w)
    in
      if ai ∧ fp_float_zero wide b ∨ bi ∧ fp_float_zero wide a then invalid
      else if ai ∨ bi then
        if ci ∧ sign ≠ (c && mask) then invalid
        else (clear_flags, sign ‖ if wide then f64_inf else w2w f32_inf)
      else if ci then (clear_flags,c)
      else if wide then f64_fma_finite mode a b c
      else let (ieee,w) = f32_fma_finite mode (w2w a) (w2w b) (w2w c) in (ieee,w2w w)
End

Definition fp_fma_lane_def:
  fp_fma_lane wide negate subtract mxcsr a b c =
    if fp_float_nan wide a ∨ fp_float_nan wide b ∨ fp_float_nan wide c then
      (fp_float_quiet wide (if fp_float_nan wide a then a else if fp_float_nan wide b then b else c),
       if fp_float_signalling wide a ∨ fp_float_signalling wide b ∨ fp_float_signalling wide c
       then 1w else 0w)
    else
      let mask = fp_float_sign_mask wide;
          a = fp_float_daz wide mxcsr a ⊕ (if negate then mask else 0w);
          b = fp_float_daz wide mxcsr b;
          c = fp_float_daz wide mxcsr c ⊕ (if subtract then mask else 0w);
          (ieee,w) = fp_fma_arithmetic wide (fp_rounding mxcsr) a b c;
          de = (¬ieee.InvalidOp ∧
                (fp_float_subnormal wide a ∨ fp_float_subnormal wide b ∨ fp_float_subnormal wide c));
          flush = (word_bit 15 mxcsr ∧ (ieee.Underflow_AfterRounding ∨
                   ¬ieee.Precision ∧ fp_float_subnormal wide w))
      in (if flush then w && mask else w, fp_exception_bits ieee de flush)
End

Definition fma_signs_def:
  fma_signs FmaAdd = (F,F,F) ∧
  fma_signs FmaSub = (F,T,T) ∧
  fma_signs FmaNegAdd = (T,F,F) ∧
  fma_signs FmaNegSub = (T,T,T) ∧
  fma_signs FmaAddSub = (F,T,F) ∧
  fma_signs FmaSubAdd = (F,F,T)
End

Definition fma_scalar_signs_def:
  fma_scalar_signs FmaScalarAdd = fma_signs FmaAdd ∧
  fma_scalar_signs FmaScalarSub = fma_signs FmaSub ∧
  fma_scalar_signs FmaScalarNegAdd = fma_signs FmaNegAdd ∧
  fma_scalar_signs FmaScalarNegSub = fma_signs FmaNegSub
End

Definition fma_operands_def:
  fma_operands Fma132 d v src = (d,src,v) ∧
  fma_operands Fma213 d v src = (v,d,src) ∧
  fma_operands Fma231 d v src = (v,src,d)
End

Definition fp_fma_lanes_def:
  fp_fma_lanes 0 wide signs mxcsr a b c d = (d,0w) ∧
  fp_fma_lanes (SUC n) wide signs mxcsr a b c d =
    let bits = if wide then 64 else 32;
        (negate,subtract_even,subtract_odd) = signs;
        (result,flags) = fp_fma_lanes n wide signs mxcsr a b c d;
        (w,raised) = fp_fma_lane wide negate (if EVEN n then subtract_even else subtract_odd) mxcsr
                       (w2w (lane bits n a)) (w2w (lane bits n b)) (w2w (lane bits n c))
    in (insert_lane bits n result (w2w w), flags ‖ raised)
End

Definition vfma_half_def:
  vfma_half wide scalar signs order mxcsr d v src =
    let (a,b,c) = fma_operands order d v src;
        count = if scalar then 1 else if wide then 2 else 4
    in fp_fma_lanes count wide signs mxcsr a b c d
End

Definition fp_to_integer_def:
  fp_to_integer wide mode (w:word64) =
    if wide then f64_to_int mode w else f32_to_int mode (w2w w)
End

Definition fp_to_signed_def:
  fp_to_signed wide (truncate:bool) (bits:num) mxcsr src =
    let m = if truncate then roundTowardZero else fp_rounding mxcsr;
        limit = (&(2 ** (bits - 1)) : int);
        indefinite = (n2w (2 ** (bits - 1)) : word64, 1w : word32)
    in
      case fp_to_integer wide m (fp_float_daz wide mxcsr src) of
        NONE => indefinite
      | SOME (i, inexact) =>
          if i < -limit ∨ limit ≤ i then indefinite
          else (i2w i, if inexact then 32w else 0w)
End

Definition sd_to_signed_def:
  sd_to_signed truncate bits mxcsr src = fp_to_signed T truncate bits mxcsr src
End

Definition fp_from_integer_def:
  fp_from_integer wide mode z =
    if wide then f64_from_int mode z
    else let (flags, w) = f32_from_int mode z in (flags, w2w w)
End

Definition fp_round_lane_def:
  fp_round_lane wide imm mxcsr (w:word64) =
    let w = fp_float_daz wide mxcsr w;
        mode = fp_rounding (if word_bit 2 imm then mxcsr else w2w (imm && 3w : word8) << 13)
    in
      if fp_float_nan wide w then
        (fp_float_quiet wide w, if fp_float_signalling wide w then 1w else (0w:word32))
      else case fp_to_integer wide mode w of
        SOME (z,T) =>
          (if z = 0 then w && fp_float_sign_mask wide else SND (fp_from_integer wide mode z),
           if word_bit 3 imm then 0w else 32w)
      | _ => (w,0w)
End

Definition fp_vector_size_def:
  fp_vector_size fmt =
    case fmt of PS => (32,4) | PD => (64,2) | SS => (32,1) | SD => (64,1)
End

Definition fp_vector_lane_def:
  fp_vector_lane bits count op mxcsr a b i =
    let wide = (bits = 64);
        x = w2w (lane bits i a); y = w2w (lane bits i b)
    in case op of
      FpArith arith => fp_arith_lane wide arith mxcsr x y
    | FpAddSub => fp_arith_lane wide (if EVEN i then SubSD else AddSD) mxcsr x y
    | FpHorizontal subtract =>
        let v = if i < count DIV 2 then a else b;
            low = 2 * (i MOD (count DIV 2))
        in fp_arith_lane wide (if subtract then SubSD else AddSD) mxcsr
             (w2w (lane bits low v)) (w2w (lane bits (low + 1) v))
    | FpRound imm => fp_round_lane wide imm mxcsr y
    | FpDot _ => (0w,0w)
End

Definition fp_vector_lanes_def:
  fp_vector_lanes 0 bits count op mxcsr a b = (a,0w) ∧
  fp_vector_lanes (SUC n) bits count op mxcsr a b =
    let (result, flags) = fp_vector_lanes n bits count op mxcsr a b;
        (w, raised) = fp_vector_lane bits count op mxcsr a b n
    in (insert_lane bits n result (w2w w), flags ‖ raised)
End

Definition fp_dot_mul_def:
  fp_dot_mul bits imm mxcsr a b i =
    if word_bit (i + 4) imm then
      fp_arith_lane (bits = 64) MulSD mxcsr (w2w (lane bits i a)) (w2w (lane bits i b))
    else (0w,0w)
End

Definition fp_dot_pair_def:
  fp_dot_pair bits imm mxcsr a b i =
    let (lo, flo) = fp_dot_mul bits imm mxcsr a b i;
        (hi, fhi) = fp_dot_mul bits imm mxcsr a b (i + 1);
        (w, fsum) = fp_arith_lane (bits = 64) AddSD mxcsr lo hi
    in (w, flo ‖ fhi ‖ fsum)
End

Definition fp_dot_mask_def:
  fp_dot_mask 0 bits imm (w:word64) = (0w:word128) ∧
  fp_dot_mask (SUC n) bits imm w =
    let acc = fp_dot_mask n bits imm w in
      if word_bit n imm then insert_lane bits n acc (w2w w) else acc
End

Definition fp_dot_def:
  fp_dot bits count imm mxcsr a b =
    let (lo, flo) = fp_dot_pair bits imm mxcsr a b 0;
        (w, flags) = if bits = 64 then (lo, flo) else
          let (hi, fhi) = fp_dot_pair bits imm mxcsr a b 2;
              (sum, fsum) = fp_arith_lane F AddSD mxcsr lo hi
          in (sum, flo ‖ fhi ‖ fsum)
    in if fp_float_nan (bits = 64) w then NONE
       else SOME (fp_dot_mask count bits imm w, flags)
End

Definition fp_vector_result_def:
  fp_vector_result fmt op mxcsr a b =
    let (bits,count) = fp_vector_size fmt in
      case op of
        FpDot imm => fp_dot bits count imm mxcsr a b
      | _ => SOME (fp_vector_lanes count bits count op mxcsr a b)
End

Definition fp_convert_bytes_def:
  fp_convert_bytes op =
    case op of CvtPS2PD => 8 | CvtSS2SD => 4 | CvtSD2SS => 8 | _ => 16
End

Definition fp_widen_def:
  fp_widen mxcsr (w:word32) =
    let a = ss_daz mxcsr w; sign = f32_sign a in
      if f32_is_nan a then
        (f64_with_sign sign (0x7FF8000000000000w ‖
           (w2w (a && 0x007FFFFFw) << 29)),
         if f32_is_signalling a then 1w else (0w:word32))
      else if f32_is_inf a then (f64_with_sign sign f64_inf,0w)
      else (SND (f64_round_flags (fp_rounding mxcsr) sign (f32_units a * 2 ** 925) 1),
            if f32_is_subnormal a then 2w else 0w)
End

Definition fp_narrow_def:
  fp_narrow mxcsr (w:word64) =
    let a = sd_daz mxcsr w; sign = f64_sign a in
      if f64_is_nan a then
        (f32_with_sign sign (0x7FC00000w ‖ (w2w (a >>> 29) && 0x007FFFFFw)),
         if f64_is_signalling a then 1w else 0w)
      else if f64_is_inf a then (f32_with_sign sign f32_inf,0w)
      else
        let (ieee, result) = f32_round_flags (fp_rounding mxcsr) sign (f64_units a) (2 ** 925);
            flush = (word_bit 15 mxcsr ∧ (ieee.Underflow_AfterRounding ∨
                                       ¬ieee.Precision ∧ f32_is_subnormal result))
        in (if flush then result && 0x80000000w else result,
            fp_exception_bits ieee (f64_is_subnormal a) flush)
End

Definition fp_convert_lane_def:
  fp_convert_lane op mxcsr (v:word128) i =
    case op of
      CvtPS2PD => fp_widen mxcsr (lane32 i v)
    | CvtSS2SD => fp_widen mxcsr (lane32 i v)
    | CvtPD2PS => let (w, flags) = fp_narrow mxcsr (w2w (lane 64 i v)) in (w2w w, flags)
    | CvtSD2SS => let (w, flags) = fp_narrow mxcsr (w2w v) in (w2w w, flags)
    | CvtDQ2PS =>
        let (ieee, w) = f32_from_int (fp_rounding mxcsr) (w2i (lane32 i v))
        in (w2w w, fp_exception_bits ieee F F)
    | CvtPS2DQ truncate => fp_to_signed F truncate 32 mxcsr (w2w (lane32 i v))
End

Definition fp_convert_lanes_def:
  fp_convert_lanes 0 bits op mxcsr dst v = (dst,0w) ∧
  fp_convert_lanes (SUC n) bits op mxcsr dst v =
    let (w, raised) = fp_convert_lane op mxcsr v n;
        (result, flags) = fp_convert_lanes n bits op mxcsr dst v
    in (insert_lane bits n result (w2w w), flags ‖ raised)
End

Definition fp_convert_result_def:
  fp_convert_result op mxcsr dst v =
    case op of
      CvtSS2SD => fp_convert_lanes 1 64 op mxcsr dst v
    | CvtSD2SS => fp_convert_lanes 1 32 op mxcsr dst v
    | CvtPS2PD => fp_convert_lanes 2 64 op mxcsr 0w v
    | CvtPD2PS => fp_convert_lanes 2 32 op mxcsr 0w v
    | _ => fp_convert_lanes 4 32 op mxcsr 0w v
End

Definition fp_dq2pd_result_def:
  fp_dq2pd_result mxcsr (v:word128) =
    let m = fp_rounding mxcsr;
        lo = SND (f64_from_int m (w2i (lane32 0 v)));
        hi = SND (f64_from_int m (w2i (lane32 1 v)))
    in (hi @@ lo) : word128
End

Definition fp_pd2dq_result_def:
  fp_pd2dq_result truncate mxcsr (v:word128) =
    let (lo,flo) = sd_to_signed truncate 32 mxcsr (w2w v);
        (hi,fhi) = sd_to_signed truncate 32 mxcsr (w2w (v >>> 64));
        r : word64 = (w2w hi : word32) @@ (w2w lo : word32)
    in (w2w r : word128, flo ‖ fhi)
End

Definition vfp_layout_def:
  vfp_layout VPs128 = (V128, PS) ∧
  vfp_layout VPs256 = (V256, PS) ∧
  vfp_layout VPd128 = (V128, PD) ∧
  vfp_layout VPd256 = (V256, PD) ∧
  vfp_layout VSs = (V128, SS) ∧
  vfp_layout VSd = (V128, SD)
End

Definition vfp_dot_layout_def:
  vfp_dot_layout VDotPs128 = (V128, PS) ∧
  vfp_dot_layout VDotPs256 = (V256, PS) ∧
  vfp_dot_layout VDotPd128 = (V128, PD)
End

Definition vfp_horizontal_op_def:
  vfp_horizontal_op VAddSub = FpAddSub ∧
  vfp_horizontal_op VHadd = FpHorizontal F ∧
  vfp_horizontal_op VHsub = FpHorizontal T
End

Definition vfp_approx_layout_def:
  vfp_approx_layout VApproxPs128 = (V128, F, 16n) ∧
  vfp_approx_layout VApproxPs256 = (V256, F, 32n) ∧
  vfp_approx_layout VApproxSs = (V128, T, 4n)
End

Definition vfp_lane_result_def:
  vfp_lane_result fmt (INL op) mxcsr a b =
    (let (bits,count) = fp_vector_size fmt in
       SOME (fp_lanes count (bits = 64) op mxcsr a b)) ∧
  vfp_lane_result fmt (INR op) mxcsr a b =
    fp_vector_result fmt op mxcsr a b
End

Definition write_vfp_def:
  write_vfp ops vl d lo hi raised len s =
    write_vex_vec ops vl d lo hi s with
      <| mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>
End

Definition execute_vfp_def:
  execute_vfp ops (vl,fmt) op d v src len s =
    if ¬fp_masked s.mxcsr then Fault Unsupported
    else
      let (bits,count) = fp_vector_size fmt;
          bytes = if vl = V256 then 32 else bits * count DIV 8
      in
        case read_vex_vec ops s len bytes src of
          Fault k => Fault k
        | Next (lo,hi) =>
            case vfp_lane_result fmt op s.mxcsr (read_xmm ops s v) lo of
              NONE => Fault Unsupported
            | SOME (r,raised) =>
                if vl = V128 then Next (write_vfp ops V128 d r 0w raised len s)
                else
                  case vfp_lane_result fmt op s.mxcsr (read_ymmh ops s v) hi of
                    NONE => Fault Unsupported
                  | SOME (rhi,fhi) => Next (write_vfp ops V256 d r rhi (raised ‖ fhi) len s)
End

Definition execute_vfma_def:
  execute_vfma ops vl wide scalar signs order d v src len s =
    if ¬fp_masked s.mxcsr then Fault Unsupported
    else
      let bytes = if scalar then (if wide then 8 else 4) else vex_bytes vl in
        case read_vex_vec ops s len bytes src of
          Fault k => Fault k
        | Next (lo,hi) =>
            let (r,raised) = vfma_half wide scalar signs order s.mxcsr
                              (read_xmm ops s d) (read_xmm ops s v) lo in
              if vl = V128 then Next (write_vfp ops V128 d r 0w raised len s)
              else
                let (rhi,fhi) = vfma_half wide scalar signs order s.mxcsr
                                  (read_ymmh ops s d) (read_ymmh ops s v) hi
                in Next (write_vfp ops V256 d r rhi (raised ‖ fhi) len s)
End

Definition vfp_convert_widens_def:
  vfp_convert_widens op ⇔ op = VCvtPS2PD ∨ op = VCvtDQ2PD
End

Definition vfp_convert_narrows_def:
  vfp_convert_narrows op ⇔ op = VCvtPD2PS ∨ op = VCvtPD2DQ ∨ op = VCvtTPD2DQ
End

Definition vfp_convert_half_def:
  vfp_convert_half op mxcsr (src:word128) =
    case op of
      VCvtPS2PD => fp_convert_result CvtPS2PD mxcsr 0w src
    | VCvtPD2PS => fp_convert_result CvtPD2PS mxcsr 0w src
    | VCvtDQ2PS => fp_convert_result CvtDQ2PS mxcsr 0w src
    | VCvtPS2DQ => fp_convert_result (CvtPS2DQ F) mxcsr 0w src
    | VCvtTPS2DQ => fp_convert_result (CvtPS2DQ T) mxcsr 0w src
    | VCvtDQ2PD => (fp_dq2pd_result mxcsr src, 0w)
    | VCvtPD2DQ => fp_pd2dq_result F mxcsr src
    | VCvtTPD2DQ => fp_pd2dq_result T mxcsr src
End

Definition execute_vfp_convert_def:
  execute_vfp_convert ops vl op d src len s =
    if ¬fp_masked s.mxcsr then Fault Unsupported
    else
      let widen = vfp_convert_widens op;
          bytes = if widen then vex_bytes vl DIV 2 else vex_bytes vl
      in
        case read_vex_vec ops s len bytes src of
          Fault k => Fault k
        | Next (lo,hi) =>
            let (r,raised) = vfp_convert_half op s.mxcsr lo in
              if vl = V128 then Next (write_vfp ops V128 d r 0w raised len s)
              else
                let (rhi,fhi) = vfp_convert_half op s.mxcsr (if widen then lo >>> 64 else hi);
                    flags = raised ‖ fhi
                in
                  if vfp_convert_narrows op then
                    Next (write_vfp ops V128 d ((w2w rhi:word64) @@ (w2w r:word64)) 0w flags len s)
                  else Next (write_vfp ops V256 d r rhi flags len s)
End

Definition f16c_widen_lane_def:
  f16c_widen_lane w =
    (f16_to_f32 w, if f16_is_nan w ∧ f16_frac w < 512 then 1w else 0w : word32)
End

Definition f16c_narrow_lane_def:
  f16c_narrow_lane mxcsr mode w =
    let a = ss_daz mxcsr w; sign = f32_sign a in
    if f32_is_nan a then
      (f16_with_sign sign (0x7E00w ‖ (w2w (a >>> 13) && 0x03FFw)),
       if f32_is_signalling a then 1w else 0w)
    else if f32_is_inf a then (f16_with_sign sign f16_inf, 0w)
    else
      let (ieee, result) = f32_to_f16_finite mode a in
      (result, fp_exception_bits ieee (f32_is_subnormal a) F)
End

Definition f16c_lanes_def:
  f16c_lanes 0 widen mxcsr mode src = (0w, 0w) ∧
  f16c_lanes (SUC n) widen mxcsr mode src =
    let (result, raised) = f16c_lanes n widen mxcsr mode src;
        (value, flags) =
          if widen then
            let (w, f) = f16c_widen_lane (w2w (lane 16 n src)) in (w2w w, f)
          else
            let (w, f) = f16c_narrow_lane mxcsr mode (lane32 n src) in (w2w w, f)
    in (insert_lane (if widen then 32 else 16) n result value, raised ‖ flags)
End

Definition execute_vcvtph2ps_def:
  execute_vcvtph2ps ops vl d src len s =
    if ¬fp_masked s.mxcsr then Fault Unsupported
    else
      case read_vex_vec ops s len (vex_bytes vl DIV 2) src of
        Fault k => Fault k
      | Next (src, _) =>
          let (lo, flo) = f16c_lanes 4 T s.mxcsr roundTiesToEven src in
          if vl = V128 then Next (write_vfp ops V128 d lo 0w flo len s)
          else
            let (hi, fhi) = f16c_lanes 4 T s.mxcsr roundTiesToEven (src >>> 64) in
            Next (write_vfp ops V256 d lo hi (flo ‖ fhi) len s)
End

Definition write_vcvtps2ph_def:
  write_vcvtps2ph ops vl dst result raised len s =
    case dst of
      RmReg d => Next (write_vfp ops V128 d result 0w raised len s)
    | RmHigh _ => Fault Unsupported
    | RmMem a =>
        let addr = address_of ops s len a;
            t = s with mxcsr := s.mxcsr ‖ raised
        in next_rip len (if vl = V128 then store ops 8 addr (w2w result) t
                         else store128 ops addr result t)
End

Definition execute_vcvtps2ph_def:
  execute_vcvtps2ph ops vl src dst (imm:word8) len s =
    if ¬fp_masked s.mxcsr then Fault Unsupported
    else
      let mode = fp_rounding (if word_bit 2 imm then s.mxcsr else (w2w imm && 3w) << 13);
          (lo, flo) = f16c_lanes 4 F s.mxcsr mode (read_xmm ops s src)
      in if vl = V128 then write_vcvtps2ph ops vl dst lo flo len s
         else
           let (hi, fhi) = f16c_lanes 4 F s.mxcsr mode (read_ymmh ops s src) in
           write_vcvtps2ph ops vl dst (lo ‖ (hi << 64)) (flo ‖ fhi) len s
End

Definition execute_fp_arithmetic_def:
  execute_fp_arithmetic ops fmt op d src len s =
    if ¬fp_masked s.mxcsr ∨ (case op of FpRound imm => 15w <₊ imm | _ => F)
     then Fault Unsupported
     else
       let (bits,count) = fp_vector_size fmt in
       case read_vec ops s len (bits * count DIV 8) src of
         Fault k => Fault k
       | Next v =>
           case fp_vector_result fmt op s.mxcsr (read_xmm ops s d) v of
             NONE => Fault Unsupported
           | SOME (r, raised) =>
               Next (write_xmm ops d r s with <| mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)
End

(* Both instructions treat a denormal input as signed zero regardless of MXCSR. *)
Definition fp_approx_lane_def:
  fp_approx_lane cpu op a =
    let x = ss_daz 0x40w a;
        result = case op of Rcp => cpu.rcp32 x | Rsqrt => cpu.rsqrt32 x
    in
      case result of
        NONE => NONE
      | SOME w =>
          SOME (if f32_is_nan x then x ‖ 0x00400000w
                else if f32_is_zero x then x ‖ f32_inf
                else if op = Rsqrt ∧ f32_sign x then 0xFFC00000w
                else if f32_is_inf x then x && 0x80000000w
                else if op = Rcp ∧ f32_is_subnormal w then x && 0x80000000w
                else w)
End

Definition fp_approx_result_def:
  fp_approx_result cpu op scalar dst src =
    case fp_approx_lane cpu op (lane32 0 src) of
      NONE => NONE
    | SOME lo =>
        if scalar then SOME (insert_lane 32 0 dst (w2w lo))
        else
          case (fp_approx_lane cpu op (lane32 1 src),
                fp_approx_lane cpu op (lane32 2 src),
                fp_approx_lane cpu op (lane32 3 src)) of
            (SOME a, SOME b, SOME c) => SOME (lanes32 lo a b c)
          | _ => NONE
End

Theorem fp_approx_result_default_cpu[simp]:
  fp_approx_result default_cpu op scalar dst src = NONE
Proof
  Cases_on `op` >> simp[fp_approx_result_def, fp_approx_lane_def, default_cpu_def]
QED

(* One instruction of len bytes at s.rip. Operand addresses are computed in
   s, before RIP moves past the instruction. Results the SDM leaves
   undefined are selected by the run's x86_cpu parameter. *)
Definition pcmpstr_result_def:
  pcmpstr_result ops vex lsz index d b imm len s =
    let a = read_xmm ops s d;
        n = if word_bit 0 imm then 8 else 16;
        la = (case lsz of SOME sz => str_elen sz n (read_reg ops s 0w)
                        | NONE => str_ilen imm a n);
        lb = (case lsz of SOME sz => str_elen sz n (read_reg ops s 2w)
                        | NONE => str_ilen imm b n);
        m = str_mask imm a la b lb n n;
        t = s with <| flags := <| CF := (m ≠ 0w); PF := F; AF := F; ZF := (lb < n);
                                 SF := (la < n); OF := word_bit 0 m |>;
                      rip := s.rip + n2w len |>
    in
      (if index then write_reg ops 1w (n2w (str_index (word_bit 6 imm) m n n)) t
            else
               let mask = if word_bit 6 imm then expand_mask (128 DIV n) n m else w2w m in
                 if vex then write_vex_vec ops V128 0w mask 0w t else write_xmm ops 0w mask t)
End

Definition vstr_size_def:
  vstr_size VImplicit = NONE ∧ vstr_size VExplicit32 = SOME S32 ∧ vstr_size VExplicit64 = SOME S64
End

Definition x87_pending_def:
  x87_pending x ⇔ x.fsw && ¬x.fcw && 0x3Fw ≠ 0w
End

Definition x87_cc_def:
  x87_cc u c1 x =
    x with fsw := (x.fsw && ¬0x4700w) ||
      (if u.CF then 0x0100w else 0w) ||
      (if c1 then 0x0200w else 0w) ||
      (if u.PF then 0x0400w else 0w) ||
      (if u.ZF then 0x4000w else 0w)
End

Definition x87_empty_def:
  x87_empty x r ⇔ ¬word_bit (w2n r) x.tags
End

Definition x87_free_def:
  x87_free r x = x with tags := x.tags && ¬(1w << w2n r)
End

Definition x87_pop_def:
  x87_pop x = x87_free x.top (x with top := x.top + 1w)
End

Definition x87_indefinite_def:
  x87_indefinite = f80_indefinite
End

Definition x87_stack_status_def:
  x87_stack_status u x87_fault x87_overflow x =
    let y = x87_cc u (x87_fault ∧ x87_overflow) x in
      if x87_fault then y with fsw := y.fsw || 0x0041w else y
End

Definition x87_push_def:
  x87_push ops u x87_underflow v len s =
    let x = s.x87; r = x.top - 1w; x87_overflow = (¬x87_underflow ∧ ¬x87_empty x r);
        x87_fault = (x87_underflow ∨ x87_overflow)
    in
      if x87_fault ∧ ¬word_bit 0 x.fcw then Fault Unsupported
      else
        let y = x87_write_phys ops r (if x87_fault then x87_indefinite else v)
                  (x87_stack_status u x87_fault x87_overflow x)
        in
          Next (s with <| x87 := y with top := r; rip := s.rip + n2w len |>)
End

Definition x87_arith_load_def:
  x87_arith_load ops double a s =
    case load ops (if double then 8 else 4) a s of
      NONE => NONE
    | SOME w =>
        if double then
          SOME (f80_widen 52 1023 (f64_sign w) (f64_exp w) (f64_frac w),
                f64_is_subnormal w)
        else
          let v = w2w w : word32 in
          SOME (f80_widen 23 127 (f32_sign v) (f32_exp v) (f32_frac v),
                f32_is_subnormal v)
End

Definition x87_arith_write_def:
  x87_arith_write ops u dst pop empty calc len s =
    let (v, flags, up) = if empty then (x87_indefinite, 0x41w, F) else calc;
        x = s.x87
    in if flags && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
       else
         let y = x87_write_phys ops dst v (x87_cc u up (x with fsw := x.fsw || flags))
         in Next (s with <| x87 := (if pop then x87_pop y else y); rip := s.rip + n2w len |>)
End

Definition x87_load_integer_def:
  x87_load_integer sz w =
    let i = w2i (sign_extend sz w) in f80_integer (i < 0) (Num (ABS i))
End

Definition x87_constant_word_def:
  x87_constant_word k m =
    let (lower, nearest_up, inexact) =
      case k of
        X87One => (0x3FFF8000000000000000w, F, F)
      | X87L2T => (0x4000D49A784BCD1B8AFEw, F, T)
      | X87L2E => (0x3FFFB8AA3B295C17F0BBw, T, T)
      | X87Pi  => (0x4000C90FDAA22168C234w, T, T)
      | X87Lg2 => (0x3FFD9A209A84FBCFF798w, T, T)
      | X87Ln2 => (0x3FFEB17217F7D1CF79ABw, T, T)
      | X87Zero => (0w, F, F)
    in (lower + if inexact ∧ (m = roundTowardPositive ∨ m = roundTiesToEven ∧ nearest_up)
                then 1w else 0w) : word80
End

Definition x87_compare_result_def:
  x87_compare_result integer_flags pops empty calc len s =
    let x = s.x87;
        (rel, flags) = if empty then (F80Unordered, 0x41w) else calc;
        cond = <| CF := (rel = F80Less ∨ rel = F80Unordered);
                  PF := (rel = F80Unordered); AF := F;
                  ZF := (rel = F80Equal ∨ rel = F80Unordered); SF := F; OF := F |>;
        y = x with fsw := x.fsw || flags;
        z = if ¬integer_flags then x87_cc cond F y
            else if empty then y with fsw := y.fsw && ¬0x0200w
            else y
    in if flags && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
       else Next (s with <| x87 := (if pops = 0 then z
                                   else if pops = 1 then x87_pop z else x87_pop (x87_pop z));
                            flags := (if integer_flags then cond else s.flags);
                            rip := s.rip + n2w len |>)
End

Definition x87_examine_def:
  x87_examine empty w =
    let c = f80_class w in
      <| CF := (empty ∨ f80_is_nan c ∨ c = B80Infinity);
         PF := (¬empty ∧ (c = B80Normal ∨ c = B80Infinity ∨ f80_denormal c));
         ZF := (empty ∨ c = B80Zero ∨ f80_denormal c);
         AF := F; SF := F; OF := F |>
End

Definition x87_push_float_def:
  x87_push_float ops u denormal v len s =
    let x = s.x87; c = f80_class v;
        (value, flags, _) = if c = B80SignallingNaN then f80_nan_result c c v v
                           else (v, if denormal then 2w else 0w, F)
    in if ¬x87_empty x (x.top - 1w) then x87_push ops u F v len s
       else if flags && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
       else x87_push ops u F value len (s with x87 := x with fsw := x.fsw || flags)
End

Definition x87_store_result_def:
  x87_store_result ops u sz pop a calc len s =
    let x = s.x87; (value, flags, up) = calc;
        y = x87_cc u up (x with fsw := x.fsw || flags)
    in if flags && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
       else next_rip len (store ops (size_bytes sz) (address_of ops s len a) value
                            (s with x87 := if pop then x87_pop y else y))
End

Definition x87_extract_result_def:
  x87_extract_result ops u v len s =
    let x = s.x87; dst = x.top - 1w;
        underflow = x87_empty x x.top;
        overflow = (¬underflow ∧ ¬x87_empty x dst);
        stack_fault = (underflow ∨ overflow);
        (sig_value, exponent, flags) =
          if stack_fault then (x87_indefinite, x87_indefinite, 0x41w)
          else f80_extract v;
        y = x87_cc u overflow (x with fsw := x.fsw || flags);
        z = x87_write_phys ops dst sig_value (x87_write_phys ops x.top exponent y)
    in if flags && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
       else Next (s with <| x87 := z with top := dst; rip := s.rip + n2w len |>)
End

Definition x87_remainder_write_def:
  x87_remainder_write ops u calc len s =
    let x = s.x87; (v, flags, quotient) = calc;
        cond = case quotient of
                 NONE => u
               | SOME q => u with <| CF := BIT 2 q; OF := BIT 0 q; PF := F; ZF := BIT 1 q |>;
        y = x87_write_phys ops x.top v (x87_cc cond cond.OF (x with fsw := x.fsw || flags))
    in if flags && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
       else Next (s with <| x87 := y; rip := s.rip + n2w len |>)
End

Definition x87_trans_approx_def:
  x87_trans_approx cpu op cw a b =
    let lift = λ(v, flags, up). (v, 0w, flags, up) in
    case op of
      X87Sin => OPTION_MAP lift (cpu.fsin cw a)
    | X87Cos => OPTION_MAP lift (cpu.fcos cw a)
    | X87SinCos => cpu.fsincos cw a
    | X87Tan => cpu.fptan cw a
    | X87Atan => OPTION_MAP lift (cpu.fpatan cw a b)
    | X87Exp2m1 => OPTION_MAP lift (cpu.f2xm1 cw a)
    | X87Log2 => OPTION_MAP lift (cpu.fyl2x cw a b)
    | X87Log2p1 => OPTION_MAP lift (cpu.fyl2xp1 cw a b)
End

Definition x87_trans_calc_def:
  x87_trans_calc cpu op cw a b =
    case x87_trans_special op (fp_rounding (w2w cw << 3)) a b of
      SOME ans => SOME ans
    | NONE => x87_trans_approx cpu op cw a b
End

Theorem x87_trans_calc_default_cpu[local]:
  x87_trans_calc default_cpu op cw a b = SOME ans ⇒
  x87_trans_calc cpu op cw a b = SOME ans
Proof
  Cases_on `op` >>
  simp[x87_trans_calc_def, x87_trans_approx_def, default_cpu_def, AllCaseEqs()]
QED

Definition x87_trans_write_def:
  x87_trans_write ops u op overflow (v, extra, raised, up) len s =
    let x = s.x87; push = x87_trans_push op; pop = x87_trans_pop op;
        y = x87_cc (if x87_trans_trig op then u with PF := F else u) (up ∨ overflow)
                   (x with fsw := x.fsw || raised);
        r = x.top + if pop then 1w else 0w;
        z = x87_write_phys ops r v y
    in
      if raised && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
      else Next (s with
        <| x87 := if push then x87_write_phys ops (x.top - 1w) extra (z with top := x.top - 1w)
                  else if pop then x87_pop z else z;
           rip := s.rip + n2w len |>)
End

Definition x87_trans_execute_def:
  x87_trans_execute ops cpu u op len s =
    let x = s.x87; src = x.top + 1w;
        a = x87_read_phys ops x x.top; b = x87_read_phys ops x src;
        underflow = (x87_empty x x.top ∨ x87_trans_pop op ∧ x87_empty x src);
        overflow = (x87_trans_push op ∧ ¬x87_empty x (x.top - 1w))
    in
      if x87_pending x then Fault Unsupported
      else if ¬underflow ∧ x87_trans_range op a then
        if overflow then Fault Unsupported else
        Next (s with <| x87 := x87_cc (u with PF := T) u.OF x; rip := s.rip + n2w len |>)
      else if underflow ∨ overflow then
        x87_trans_write ops u op (overflow ∧ ¬underflow)
          (x87_indefinite, x87_indefinite, 0x41w, F) len s
      else
        case x87_trans_calc cpu op x.fcw a b of
          NONE => Fault Unsupported
        | SOME (v, extra, reported, up) =>
            let denormal = (f80_denormal (f80_class a) ∨
                            x87_trans_pop op ∧ f80_denormal (f80_class b));
                raised = (reported && 0x3Fw) ||
                  if denormal ∧ ¬word_bit 0 reported ∧ ¬f80_is_nan (f80_class a) ∧
                     ¬(x87_trans_pop op ∧ f80_is_nan (f80_class b))
                  then 2w else 0w;
                pushed = if op = X87Tan ∧ ¬x87_tan_special_operand (f80_class a)
                         then 0x3FFF8000000000000000w else extra
            in x87_trans_write ops u op F (v, pushed, raised, up) len s
End

Theorem x87_trans_execute_default_cpu[local]:
  x87_trans_execute ops default_cpu u op len s = Next t ⇒
  x87_trans_execute ops cpu u op len s = Next t
Proof
  simp[x87_trans_execute_def, LET_THM] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  qmatch_goalsub_abbrev_tac `x87_trans_calc default_cpu op cw a b` >>
  Cases_on `x87_trans_calc default_cpu op cw a b` >> simp[] >>
  drule x87_trans_calc_default_cpu >> simp[]
QED

Definition x87_bcd_load_def:
  x87_bcd_load cpu w =
    case x87_bcd_decode 18 w of
      SOME magnitude => SOME (f80_integer (f80_sign w) magnitude)
    | NONE => cpu.fbld_invalid w
End

Definition x87_bcd_write_def:
  x87_bcd_write ops u adr (value, raised, up) len s =
    let x = s.x87; y = x87_cc u up (x with fsw := x.fsw || raised) in
      if raised && ¬x.fcw && 0x3Fw ≠ 0w then Fault Unsupported
      else next_rip len (store80 ops adr value (s with x87 := x87_pop y))
End

Definition x87_stack_tags_def:
  x87_stack_tags ops 0 x = 0w : word16 ∧
  x87_stack_tags ops (SUC n) x =
    let r = n2w n in
      x87_stack_tags ops n x ||
      (x87_full_tag (x87_empty x r) (x87_read_phys ops x r) << (2 * n))
End

Definition x87_save_regs_def:
  x87_save_regs ops pad 0 r x = [] : word8 list ∧
  x87_save_regs ops pad (SUC n) r x =
    bytes_of_num 10 (w2n (x87_read_phys ops x r)) ++ REPLICATE pad 0w ++
    x87_save_regs ops pad n (r + 1w) x
End

Definition x87_load_regs_def:
  x87_load_regs ops stride 0 r bytes st = st ∧
  x87_load_regs ops stride (SUC n) r bytes st =
    x87_load_regs ops stride n (r + 1w) (DROP stride bytes)
      (ops.put_st r (n2w (x87_image_num 10 0 bytes)) st)
End

Definition fxsave_xmms_def:
  fxsave_xmms ops 0 r xmm = [] : word8 list ∧
  fxsave_xmms ops (SUC n) r xmm =
    bytes_of_num 16 (w2n (ops.get_xmm xmm r)) ++ fxsave_xmms ops n (r + 1w) xmm
End

Definition fxrstor_xmms_def:
  fxrstor_xmms ops 0 r bytes xmm = xmm ∧
  fxrstor_xmms ops (SUC n) r bytes xmm =
    fxrstor_xmms ops n (r + 1w) (DROP 16 bytes)
      (ops.put_xmm r (n2w (x87_image_num 16 0 bytes)) xmm)
End

Definition x87_restore_env_def:
  x87_restore_env fx env x =
    let y = x with
      <| fcw := (env.control && 0x1F3Fw) || 0x0040w;
         fsw := env.status && 0x477Fw;
         top := w2w (env.status >>> 11);
         tags := if fx then w2w env.tag_word else x87_abridge_tags 8 env.tag_word;
         fip := env.pointers.ip; fdp := env.pointers.dp; fop := env.pointers.opcode;
         save_context := <| last_instruction := NONE; last_operand := NONE;
                            restored_selectors := env.selectors |> |>
    in y with fsw := y.fsw || (if x87_pending y then 0x8080w else 0w)
End

Definition x87_saved_env_def:
  x87_saved_env cpu format pending prior context cw sw tags =
    let selectors = if format = X87Fx64 then SOME (0w, 0w)
                    else cpu.x87_save_selectors format pending prior context
    in
      case cpu.x87_save_pointers format pending prior context of
        NONE => NONE
      | SOME pointers =>
          OPTION_MAP
            (λcsds. x87_encode_env format
              <| control := cw; status := sw; tag_word := tags;
                 pointers := pointers; selectors := csds |>)
            selectors
End

Theorem x87_saved_env_default_cpu[local,simp]:
  x87_saved_env default_cpu format pending prior context cw sw tags = NONE
Proof
  simp[x87_saved_env_def, default_cpu_def]
QED

Definition x87_save_env_mem_def:
  x87_save_env_mem ops cpu short full adr len s =
    let x = s.x87; format = if short then X87Env16 else X87Env32;
        count = x87_env_length short + if full then 80 else 0
    in
      if ¬access_ok ops Write count s adr then Fault Store
      else
        case x87_saved_env cpu format (x87_pending x)
               <| ip := x.fip; dp := x.fdp; opcode := x.fop |> x.save_context
               x.fcw (x87_status_word x)
               (x87_stack_tags ops 8 x) of
          NONE => Fault Unsupported
        | SOME env =>
            let bytes = env ++ if full then x87_save_regs ops 0 8 x.top x else [];
                after = if full then x87_init x.st
                        else x with <| fcw := x.fcw || 0x3Fw; fsw := x.fsw && ¬0x8080w |>
            in Next (write_bytes ops bytes adr
                         (s with <| x87 := after; rip := s.rip + n2w len |>))
End

Definition x87_restore_env_mem_def:
  x87_restore_env_mem ops short full adr len s =
    let size = x87_env_length short;
        format = if short then X87Env16 else X87Env32;
        x = s.x87
    in
      if x87_pending x then Fault Unsupported
      else if ¬access_ok ops Read (size + if full then 80 else 0) s adr then Fault Load
      else
        let y = x87_restore_env F (x87_decode_env format (read_bytes ops size s adr)) x;
            st = if full then x87_load_regs ops 10 8 y.top (read_bytes ops 80 s (adr + n2w size)) x.st
                 else x.st
        in Next (s with <| x87 := y with st := st; rip := s.rip + n2w len |>)
End

Definition fxsave_mem_def:
  fxsave_mem ops cpu wide adr len s =
    if adr && 15w ≠ 0w then Fault Alignment
    else if ¬access_ok ops Write 512 s adr then Fault Store
    else
      let x = s.x87; format = if wide then X87Fx64 else X87Fx32 in
      case (x87_saved_env cpu format (x87_pending x)
              <| ip := x.fip; dp := x.fdp; opcode := x.fop |> x.save_context
              x.fcw (x87_status_word x) (w2w x.tags), cpu.mxcsr_mask) of
        (SOME env, SOME mask) =>
          let bytes = env ++ bytes_of_num 4 (w2n (s.mxcsr && 0xFFFFw)) ++
                 bytes_of_num 4 (w2n mask) ++ x87_save_regs ops 6 8 x.top x ++
                 fxsave_xmms ops 16 0w s.xmm
          in Next (write_bytes ops bytes adr (s with rip := s.rip + n2w len))
      | _ => Fault Unsupported
End

Definition fxrstor_mem_def:
  fxrstor_mem ops wide adr len s =
    if adr && 15w ≠ 0w then Fault Alignment
    else if ¬access_ok ops Read 512 s adr then Fault Load
    else
      let bytes = read_bytes ops 416 s adr;
          mxcsr = n2w (x87_image_num 4 24 bytes) : word32;
          format = if wide then X87Fx64 else X87Fx32;
          y = x87_restore_env T (x87_decode_env format bytes) s.x87;
          st = x87_load_regs ops 16 8 y.top (DROP 32 bytes) s.x87.st;
          xmm = fxrstor_xmms ops 16 0w (DROP 160 bytes) s.xmm
      in if mxcsr >>> 16 ≠ 0w then Fault Unsupported
         else Next (s with <| x87 := y with st := st; xmm := xmm;
                              mxcsr := mxcsr; rip := s.rip + n2w len |>)
End

Definition x87_control_def:
  x87_control u X87Init x = SOME (x87_init x.st) ∧
  x87_control u X87Clear x = SOME (x87_cc u u.OF (x with fsw := x.fsw && 0x7F00w)) ∧
  x87_control u X87EnableInterrupts x = (if x87_pending x then NONE else SOME x) ∧
  x87_control u X87DisableInterrupts x = (if x87_pending x then NONE else SOME x) ∧
  x87_control u X87SetProtectedMode x = (if x87_pending x then NONE else SOME x) ∧
  x87_control u X87Wait x = (if x87_pending x then NONE else SOME (x87_cc u u.OF x)) ∧
  x87_control u X87Nop x = (if x87_pending x then NONE else SOME (x87_cc u u.OF x)) ∧
  x87_control u X87IncTop x =
    (if x87_pending x then NONE else SOME (x87_cc u F (x with top := x.top + 1w))) ∧
  x87_control u X87DecTop x =
    (if x87_pending x then NONE else SOME (x87_cc u F (x with top := x.top - 1w)))
End

Definition x87_mmx_def:
  x87_mmx x = x with <| top := 0w; tags := 0xFFw |>
End

Definition mmx_write_def:
  mmx_write ops r (v:word64) x =
    x87_mmx (x87_write_phys ops r ((0xFFFFw << 64) || w2w v) x)
End

Definition mmx_read_q_def:
  mmx_read_q ops s len (RmReg r) = SOME (w2w (x87_read_phys ops s.x87 (w2w r)) : word64) ∧
  mmx_read_q ops s len (RmHigh _) = NONE ∧
  mmx_read_q ops s len (RmMem a) = load ops 8 (address_of ops s len a) s
End

Definition mmx_write_q_def:
  mmx_write_q ops len (RmReg r) v s = Next (s with x87 := mmx_write ops (w2w r) v s.x87) ∧
  mmx_write_q ops len (RmHigh _) v s = Fault Unsupported ∧
  mmx_write_q ops len (RmMem a) v s =
    store ops 8 (address_of ops s len a) v (s with x87 := x87_mmx s.x87)
End

(* The save profile needs the encoding as well as the decoded operation.
   The old state supplies code bytes and the effective operand address. *)
Definition x87_record_last_def:
  x87_record_last (ops:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_storage) len
    (s:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_machine) operand
    (t:('f,'g,'m,'p,'x,'z,'zext,'zmask) x86_machine) =
    case SND (split_prefixes (read_bytes ops len s s.rip)) of
      op::m::_ =>
        let context = t.x87.save_context;
            opcode = ((w2w op : word11) << 8) || w2w m;
            dp = case operand of
                   NONE => context.last_operand
                 | SOME a => SOME (address_of ops s len a)
        in t with x87 := t.x87 with save_context :=
          context with <| last_instruction := SOME (s.rip, opcode); last_operand := dp |>
    | _ => t
End

Definition x87_record_result_def[simp]:
  x87_record_result ops len s operand (Fault f) = Fault f ∧
  x87_record_result ops len s operand (Next t) =
    Next (x87_record_last ops len s operand t)
End

Theorem x87_record_result_next[simp]:
  x87_record_result ops len s operand result = Next t ⇔
  ∃v. result = Next v ∧ t = x87_record_last ops len s operand v
Proof
  Cases_on `result` >> simp[EQ_SYM_EQ]
QED

Theorem x87_record_last_flags[simp]:
  (x87_record_last ops len s operand t).flags = t.flags ∧
  (x87_record_last ops len s operand t).x87.fsw = t.x87.fsw
Proof
  simp[x87_record_last_def] >>
  rpt (BasicProvers.PURE_CASE_TAC >> simp[])
QED

Definition execute_simd_ext_def:
  execute_simd_ext ops cpu (Sha op d src imm) len s =
    (case read_sha_xmm ops cpu op s len src of
       Fault f => Fault f
     | Next b =>
         Next (write_xmm ops d (sha_result op (read_xmm ops s d) b (read_xmm ops s 0w) imm) s
               with rip := s.rip + n2w len)) ∧
  execute_simd_ext ops cpu (Gfni op d src imm) len s =
    (case read_aligned_xmm ops s len src of
       Fault f => Fault f
     | Next b =>
         Next (write_xmm ops d (gfni_result op 16 (read_xmm ops s d) b imm) s
               with rip := s.rip + n2w len)) ∧
  execute_simd_ext ops cpu (VGfni vl op d v src imm) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (write_vex_vec ops vl d
                 (gfni_result op 16 (read_xmm ops s v) lo imm)
                 (gfni_result op 16 (read_ymmh ops s v) hi imm) s
               with rip := s.rip + n2w len)) ∧
  execute_simd_ext ops cpu (Vnni vl op d v src) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (write_vex_vec ops vl d
                 (vnni_result op (read_xmm ops s d) (read_xmm ops s v) lo)
                 (vnni_result op (read_ymmh ops s d) (read_ymmh ops s v) hi) s
               with rip := s.rip + n2w len)) ∧
  execute_simd_ext ops cpu (VAesRound vl op d v src) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (write_vex_vec ops vl d
                 (aes_round_result op (read_xmm ops s v) lo)
                 (aes_round_result op (read_ymmh ops s v) hi) s
               with rip := s.rip + n2w len))
End

Definition execute_x87_mmx_def:
  execute_x87_mmx ops (cpu:x86_cpu) (u:eflags) (X87Arith op form i) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; r = x.top + i;
           (dst, src) = if form = X87ToTop then (x.top, r) else (r, x.top)
       in if x87_pending x then Fault Unsupported else
         let calc = f80_arith op (f80_precision x.fcw) (fp_rounding (w2w x.fcw << 3))
                     (word_bit 4 x.fcw) F (x87_read_phys ops x dst) (x87_read_phys ops x src)
         in x87_arith_write ops u dst (form = X87ToStackPop)
              (x87_empty x dst ∨ x87_empty x src) calc len s) ∧
  execute_x87_mmx ops cpu u (X87ArithMem op double a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
         case x87_arith_load ops double (address_of ops s len a) s of
           NONE => Fault Load
         | SOME (operand, denormal) =>
             let calc = f80_arith op (f80_precision x.fcw) (fp_rounding (w2w x.fcw << 3))
                          (word_bit 4 x.fcw) denormal (x87_read_phys ops x x.top) operand
             in x87_arith_write ops u x.top F (x87_empty x x.top) calc len s) ∧
  execute_x87_mmx ops cpu u X87Sqrt len s =
    x87_record_result ops len s NONE
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
         let calc = f80_sqrt (f80_precision x.fcw) (fp_rounding (w2w x.fcw << 3))
                      (x87_read_phys ops x x.top)
         in x87_arith_write ops u x.top F (x87_empty x x.top) calc len s) ∧
  execute_x87_mmx ops cpu u (X87ArithInt op sz a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
         case load ops (size_bytes sz) (address_of ops s len a) s of
           NONE => Fault Load
         | SOME w =>
             let calc = f80_arith op (f80_precision x.fcw) (fp_rounding (w2w x.fcw << 3))
                          (word_bit 4 x.fcw) F (x87_read_phys ops x x.top) (x87_load_integer sz w)
             in x87_arith_write ops u x.top F (x87_empty x x.top) calc len s) ∧
  execute_x87_mmx ops cpu u (X87Compare quiet int_flags pops i) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; src = x.top + i;
           empty = (x87_empty x x.top ∨ x87_empty x src);
           a = x87_read_phys ops x x.top;
           b = x87_read_phys ops x src
       in if x87_pending x then Fault Unsupported
          else x87_compare_result int_flags pops empty (f80_compare quiet F a b) len s) ∧
  execute_x87_mmx ops cpu u (X87CompareMem dbl pop a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
         case x87_arith_load ops dbl (address_of ops s len a) s of
           NONE => Fault Load
         | SOME (w, denormal) =>
             x87_compare_result F (if pop then 1 else 0) (x87_empty x x.top)
               (f80_compare F denormal (x87_read_phys ops x x.top) w) len s) ∧
  execute_x87_mmx ops cpu u (X87CompareInt sz pop a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
         case load ops (size_bytes sz) (address_of ops s len a) s of
           NONE => Fault Load
         | SOME w =>
             x87_compare_result F (if pop then 1 else 0) (x87_empty x x.top)
               (f80_compare F F (x87_read_phys ops x x.top) (x87_load_integer sz w)) len s) ∧
  execute_x87_mmx ops cpu u X87Test len s =
    x87_record_result ops len s NONE
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
           x87_compare_result F 0 (x87_empty x x.top)
             (f80_compare F F (x87_read_phys ops x x.top) 0w) len s) ∧
  execute_x87_mmx ops cpu u X87Examine len s =
    x87_record_result ops len s NONE
      (let x = s.x87; v = x87_read_phys ops x x.top in
         if x87_pending x then Fault Unsupported else
           Next (s with <| x87 := x87_cc (x87_examine (x87_empty x x.top) v) (f80_sign v) x;
                           rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (X87Cmov cc i) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; src = x.top + i;
           empty = (x87_empty x x.top ∨ x87_empty x src)
       in if x87_pending x ∨ empty ∧ ¬word_bit 0 x.fcw then Fault Unsupported
          else
            let y = if empty then x87_stack_status u T F x else x87_cc u u.OF x;
                z = if empty ∨ condition cc s.flags then
                      x87_write_phys ops x.top
                        (if empty then x87_indefinite else x87_read_phys ops x src) y
                    else y
            in Next (s with <| x87 := z; rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (X87Sign flip) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; v = x87_read_phys ops x x.top; sign = (1w:word80) << 79 in
         if x87_pending x then Fault Unsupported else
           x87_arith_write ops u x.top F (x87_empty x x.top)
             (if flip then v ?? sign else v && ¬sign, 0w, F) len s) ∧
  execute_x87_mmx ops cpu u (X87LoadFloat dbl a) len s =
    x87_record_result ops len s (SOME a)
      (if x87_pending s.x87 then Fault Unsupported else
         case x87_arith_load ops dbl (address_of ops s len a) s of
           NONE => Fault Load
         | SOME (v, denormal) => x87_push_float ops u denormal v len s) ∧
  execute_x87_mmx ops cpu u (X87StoreFloat dbl pop a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87; empty = x87_empty x x.top;
           v = if empty then x87_indefinite else x87_read_phys ops x x.top;
           m = fp_rounding (w2w x.fcw << 3);
           sz = if dbl then S64 else S32;
           (value, flags, up) = if dbl then f80_narrow 52 11 m (word_bit 4 x.fcw) v
                               else f80_narrow 23 8 m (word_bit 4 x.fcw) v
       in if x87_pending x then Fault Unsupported else
           x87_store_result ops u sz pop a (value, if empty then 0x41w else flags, up) len s) ∧
  execute_x87_mmx ops cpu u (X87LoadInt sz a) len s =
    x87_record_result ops len s (SOME a)
      (if x87_pending s.x87 then Fault Unsupported else
         case load ops (size_bytes sz) (address_of ops s len a) s of
           NONE => Fault Load
         | SOME w => x87_push ops u F (x87_load_integer sz w) len s) ∧
  execute_x87_mmx ops cpu u (X87StoreInt mode sz a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87; bits = 8 * size_bytes sz; truncate = (mode = X87IntTruncate);
           m = if truncate then roundTowardZero else fp_rounding (w2w x.fcw << 3);
           (value, flags, up) = if x87_empty x x.top then (1w << (bits - 1), 0x41w, F)
                               else f80_to_integer bits m (x87_read_phys ops x x.top)
       in if x87_pending x then Fault Unsupported else
           x87_store_result ops u sz (mode ≠ X87IntStore) a (value, flags, up) len s) ∧
  execute_x87_mmx ops cpu u (X87LoadConst k) len s =
    x87_record_result ops len s NONE
      (if x87_pending s.x87 then Fault Unsupported else
         x87_push ops u F (x87_constant_word k (fp_rounding (w2w s.x87.fcw << 3))) len s) ∧
  execute_x87_mmx ops cpu u X87Round len s =
    x87_record_result ops len s NONE
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
           x87_arith_write ops u x.top F (x87_empty x x.top)
             (f80_round_integral (fp_rounding (w2w x.fcw << 3)) (x87_read_phys ops x x.top)) len s) ∧
  execute_x87_mmx ops cpu u X87Scale len s =
    x87_record_result ops len s NONE
      (let x = s.x87; src = x.top + 1w in
         if x87_pending x then Fault Unsupported else
           x87_arith_write ops u x.top F (x87_empty x x.top ∨ x87_empty x src)
             (f80_scale (fp_rounding (w2w x.fcw << 3)) (word_bit 4 x.fcw)
                (x87_read_phys ops x x.top) (x87_read_phys ops x src)) len s) ∧
  execute_x87_mmx ops cpu u X87Extract len s =
    x87_record_result ops len s NONE
      (if x87_pending s.x87 then Fault Unsupported else
         x87_extract_result ops u (x87_read_phys ops s.x87 s.x87.top) len s) ∧
  execute_x87_mmx ops cpu u (X87Remainder nearest) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; src = x.top + 1w in
         if x87_pending x then Fault Unsupported
         else if x87_empty x x.top ∨ x87_empty x src then
           x87_arith_write ops u x.top F T (x87_indefinite, 0w, F) len s
         else
           let a = x87_read_phys ops x x.top; b = x87_read_phys ops x src in
           case f80_remainder nearest (word_bit 4 x.fcw) a b of
             NONE =>
               (case cpu.fprem_partial nearest a b of
                  NONE => Fault Unsupported
                | SOME v =>
                    let denormal = if f80_denormal (f80_class a) ∨ f80_denormal (f80_class b)
                                   then 2w else 0w;
                        underflow = if ¬word_bit 4 x.fcw ∧ f80_class v = B80Subnormal
                                    then 16w else 0w
                    in x87_remainder_write ops (u with PF := T)
                         (v, denormal || underflow, NONE) len s)
           | SOME calc => x87_remainder_write ops u calc len s) ∧
  execute_x87_mmx ops cpu u (X87Trans op) len s =
    x87_record_result ops len s NONE
      (x87_trans_execute ops cpu u op len s) ∧
  execute_x87_mmx ops cpu u (X87LoadBCD a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported
         else case load80 ops (address_of ops s len a) s of
                NONE => Fault Load
              | SOME v =>
                  if ¬x87_empty x (x.top - 1w) then x87_push ops u F 0w len s
                  else case x87_bcd_load cpu v of
                         NONE => Fault Unsupported
                       | SOME value => x87_push ops u F value len s) ∧
  execute_x87_mmx ops cpu u (X87StoreBCD a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported
         else
           let calc = if x87_empty x x.top then (x87_bcd_indefinite, 0x41w, F)
                      else x87_bcd_store (fp_rounding (w2w x.fcw << 3))
                             (x87_read_phys ops x x.top)
           in x87_bcd_write ops u (address_of ops s len a) calc len s) ∧
  execute_x87_mmx ops cpu u (X87RestoreEnv short full a) len s =
    x87_restore_env_mem ops short full (address_of ops s len a) len s ∧
  execute_x87_mmx ops cpu u (X87SaveEnv short full a) len s =
    x87_save_env_mem ops cpu short full (address_of ops s len a) len s ∧
  execute_x87_mmx ops cpu u (FxSave wide a) len s =
    fxsave_mem ops cpu wide (address_of ops s len a) len s ∧
  execute_x87_mmx ops cpu u (FxRestore wide a) len s =
    fxrstor_mem ops wide (address_of ops s len a) len s ∧
  execute_x87_mmx ops cpu u (X87Load80 a) len s =
    x87_record_result ops len s (SOME a)
      (if x87_pending s.x87 then Fault Unsupported else
         case load80 ops (address_of ops s len a) s of
           NONE => Fault Load
         | SOME v => x87_push ops u F v len s) ∧
  execute_x87_mmx ops cpu u (X87LoadStack i) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; r = x.top + i in
         if x87_pending x then Fault Unsupported
         else x87_push ops u (x87_empty x r) (x87_read_phys ops x r) len s) ∧
  execute_x87_mmx ops cpu u (X87Store80 a) len s =
    x87_record_result ops len s (SOME a)
      (let x = s.x87; st_empty = x87_empty x x.top in
         if x87_pending x ∨ st_empty ∧ ¬word_bit 0 x.fcw then Fault Unsupported
         else
           let adr = address_of ops s len a;
               v = if st_empty then x87_indefinite else x87_read_phys ops x x.top;
               y = x87_pop (x87_stack_status u st_empty F x)
           in next_rip len (store80 ops adr v (s with x87 := y))) ∧
  execute_x87_mmx ops cpu u (X87StoreStack x87_mode i) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; st_empty = x87_empty x x.top;
           x87_fault = (st_empty ∧ x87_mode ≠ X87CopyPopNoCheck)
       in
         if x87_pending x ∨ x87_fault ∧ ¬word_bit 0 x.fcw then Fault Unsupported
         else
           let y = x87_stack_status u x87_fault F x;
               v = if x87_fault then x87_indefinite else x87_read_phys ops x x.top;
               z = if st_empty ∧ ¬x87_fault then y else x87_write_phys ops (x.top + i) v y
           in
             Next (s with <| x87 := (if x87_mode = X87Copy then z else x87_pop z);
                             rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (X87Exchange i) len s =
    x87_record_result ops len s NONE
      (let x = s.x87; r = x.top + i;
           e0 = x87_empty x x.top; ei = x87_empty x r; x87_fault = (e0 ∨ ei)
       in
         if x87_pending x ∨ x87_fault ∧ ¬word_bit 0 x.fcw then Fault Unsupported
         else
           let v0 = if e0 then x87_indefinite else x87_read_phys ops x x.top;
               vi = if ei then x87_indefinite else x87_read_phys ops x r;
               y = x87_write_phys ops r v0 (x87_stack_status u x87_fault F x)
           in Next (s with <| x87 := x87_write_phys ops x.top vi y;
                              rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (X87Free pop i) len s =
    x87_record_result ops len s NONE
      (let x = s.x87 in
         if x87_pending x then Fault Unsupported else
           let y = x87_free (x.top + i) (x87_cc u u.OF x) in
             Next (s with <| x87 := (if pop then x87_pop y else y);
                             rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (X87Control op) len s =
    (let result = case x87_control u op s.x87 of
          NONE => Fault Unsupported
        | SOME x => Next (s with <| x87 := x; rip := s.rip + n2w len |>)
     in if op = X87Nop ∨ op = X87IncTop ∨ op = X87DecTop then
          x87_record_result ops len s NONE result
        else result) ∧
  execute_x87_mmx ops cpu u (X87LoadCW a) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       case load ops 2 (address_of ops s len a) s of
         NONE => Fault Load
       | SOME v =>
           let x = s.x87 with fcw := (w2w v && 0x1F3Fw) || 0x0040w;
               fsw = (x.fsw && ¬0x8080w) || (if x87_pending x then 0x8080w else 0w)
           in Next (s with <| x87 := x87_cc u u.OF (x with fsw := fsw);
                              rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (X87StoreCW a) len s =
    next_rip len (store ops 2 (address_of ops s len a) (w2w s.x87.fcw)
                  (s with x87 := x87_cc u u.OF s.x87)) ∧
  execute_x87_mmx ops cpu u (X87StoreSW d) len s =
    next_rip len (write_operand ops S16 (s with x87 := x87_cc u u.OF s.x87)
                    len d (w2w (x87_status_word s.x87))) ∧
  execute_x87_mmx ops cpu u (MmxLoad sz r src) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       case read_operand ops sz s len src of
         NONE => Fault Load
       | SOME v => Next (s with <| x87 := mmx_write ops r v s.x87;
                                   rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxStore sz d r) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       next_rip len (write_operand ops sz (s with x87 := x87_mmx s.x87)
                    len d (w2w (x87_read_phys ops s.x87 r)))) ∧
  execute_x87_mmx ops cpu u (MmxLoadQ r src) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       case mmx_read_q ops s len src of
         NONE => Fault Load
       | SOME v => Next (s with <| x87 := mmx_write ops r v s.x87;
                                   rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxStoreQ d r) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       next_rip len (mmx_write_q ops len d (w2w (x87_read_phys ops s.x87 r)) s)) ∧
  execute_x87_mmx ops cpu u (MmxPacked op d src) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       let v = case src of
                 RmMem a =>
                   if op = PUNPCKLBW ∨ op = PUNPCKLWD ∨ op = PUNPCKLDQ then
                     load ops 4 (address_of ops s len a) s
                   else mmx_read_q ops s len src
               | _ => mmx_read_q ops s len src
       in case v of
            NONE => Fault Load
          | SOME b =>
              let a : word64 = w2w (x87_read_phys ops s.x87 d);
                  r = pbinop_result 64 op (w2w a) (w2w b)
              in Next (s with <| x87 := mmx_write ops d (w2w r) s.x87;
                                 rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxPackedImm op d src imm) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       case mmx_read_q ops s len src of
         NONE => Fault Load
       | SOME b =>
           let a : word64 = w2w (x87_read_phys ops s.x87 d);
               r = pimm_result 64 op (w2w a) (w2w b) imm
           in Next (s with <| x87 := mmx_write ops d (w2w r) s.x87;
                              rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxShift op d imm) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       let a : word64 = w2w (x87_read_phys ops s.x87 d);
           r = pbinop_result 64 op (w2w a) (w2w imm)
       in Next (s with <| x87 := mmx_write ops d (w2w r) s.x87;
                          rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxInsert d src imm) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       case read_operand ops S16 s len src of
         NONE => Fault Load
       | SOME v =>
           let a : word64 = w2w (x87_read_phys ops s.x87 d);
               r = insert_lane 16 (w2n (w2w imm : word2)) (w2w a) (w2w v)
           in Next (s with <| x87 := mmx_write ops d (w2w r) s.x87;
                              rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxExtract d src imm) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       let a : word64 = w2w (x87_read_phys ops s.x87 src);
           r : word16 = w2w (a >>> (16 * w2n (w2w imm : word2)))
       in Next (write_reg ops d (w2w r) s
                with <| x87 := x87_mmx s.x87; rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxMovmsk d src) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       let a : word64 = w2w (x87_read_phys ops s.x87 src)
       in Next (write_reg ops d (byte_signs 8 (w2w a)) s
                with <| x87 := x87_mmx s.x87; rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (MmxMaskmov a32 seg src mask) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       let off = read_reg ops s 7w && size_mask (addr_reg_size a32);
           a = segment_base seg s + off
       in
         (* Write permission includes Read across the entire operand. *)
         if access_ok ops Write 8 s a then
           let v : word64 = w2w (x87_read_phys ops s.x87 src);
               m : word64 = w2w (x87_read_phys ops s.x87 mask)
           in Next (write_masked_bytes ops 8 a (w2w v) (w2w m) s
                    with <| x87 := x87_mmx s.x87; rip := s.rip + n2w len |>)
         else Fault Store) ∧
  execute_x87_mmx ops cpu u (Movdq2q d src) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       Next (s with <| x87 := mmx_write ops d (w2w (read_xmm ops s src)) s.x87;
                       rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (Movq2dq d src) len s =
    (if x87_pending s.x87 then Fault Unsupported else
       let a : word64 = w2w (x87_read_phys ops s.x87 src)
       in Next (write_xmm ops d (w2w a) s
                with <| x87 := x87_mmx s.x87; rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (CvtPi2Xmm pd d src) len s =
    (let touches = case src of RmMem _ => F | _ => T in
       if touches ∧ x87_pending s.x87 ∨ ¬pd ∧ ¬fp_masked s.mxcsr then Fault Unsupported else
         case mmx_read_q ops s len src of
           NONE => Fault Load
         | SOME v =>
             let (r, raised) =
                   if pd then (fp_dq2pd_result s.mxcsr (w2w v), 0w)
                   else fp_convert_lanes 2 32 CvtDQ2PS s.mxcsr (read_xmm ops s d) (w2w v)
             in Next (write_xmm ops d r s with
                      <| x87 := (if touches then x87_mmx s.x87 else s.x87);
                         mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u (CvtXmm2Pi pd truncate d src) len s =
    (if x87_pending s.x87 ∨ ¬fp_masked s.mxcsr then Fault Unsupported else
       case (if pd then read_aligned_xmm ops s len src else read_vec ops s len 8 src) of
         Fault k => Fault k
       | Next v =>
           let (r, raised) =
                 if pd then fp_pd2dq_result truncate s.mxcsr v
                 else fp_convert_lanes 2 32 (CvtPS2DQ truncate) s.mxcsr 0w v
           in Next (s with <| x87 := mmx_write ops d (w2w r) s.x87;
                              mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_x87_mmx ops cpu u Emms len s =
    (if x87_pending s.x87 then Fault Unsupported
     else Next (s with <| x87 := s.x87 with <| top := 0w; tags := 0w |>;
                          rip := s.rip + n2w len |>))
End

Definition execute_sse_def:
  execute_sse ops (cpu:x86_cpu) (u:eflags) (Ldmxcsr a) len s =
    (case load ops 4 (address_of ops s len a) s of
       NONE => Fault Load
     | SOME v =>
         if v >>> 16 ≠ 0w then Fault Unsupported
         else Next (s with <| mxcsr := w2w v; rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (Stmxcsr a) len s =
    next_rip len (store ops 4 (address_of ops s len a) (w2w (s.mxcsr && 0xFFFFw)) s) ∧
  execute_sse ops cpu u (FpBinary fmt op d src) len s =
    (if ¬fp_masked s.mxcsr ∨ (case op of FpCmp imm => 7w <₊ imm | _ => F)
     then Fault Unsupported
     else
       let wide = (fmt = PD ∨ fmt = SD); scalar = (fmt = SS ∨ fmt = SD);
           bytes = if wide then 8 else 4 in
       case read_vec ops s len (if scalar then bytes else 16) src of
         Fault k => Fault k
       | Next v =>
           let (r, flags) = fp_lanes (if scalar then 1 else 16 DIV bytes) wide op s.mxcsr
                                     (read_xmm ops s d) v in
           Next (write_xmm ops d r s with <| mxcsr := s.mxcsr ‖ flags; rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (Comis wide signalling d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else
       case read_vec ops s len (if wide then 8 else 4) src of
         Fault k => Fault k
       | Next v =>
           let (order, raised, _, _) =
                 fp_operands wide s.mxcsr signalling (w2w (read_xmm ops s d)) (w2w v);
               flags = <| CF := (order = LT ∨ order = UN); PF := (order = UN); AF := F;
                          ZF := (order = EQ ∨ order = UN); SF := F; OF := F |> in
           Next (s with <| flags := flags; mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (ScalarSD op d src) len s =
    execute_fp_arithmetic ops SD (FpArith op) d src len s ∧
  execute_sse ops cpu u (CvtSI2SD sz d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v =>
         let (ieee, r) = f64_from_int (fp_rounding s.mxcsr) (w2i (sign_extend sz v));
             dst = read_xmm ops s d in
         Next (write_xmm ops d (insert_lane 64 0 dst (w2w r)) s with
               <| mxcsr := s.mxcsr ‖ fp_exception_bits ieee F F;
                  rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (CvtSD2SI truncate sz d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else case read_vec ops s len 8 src of
       Fault k => Fault k
     | Next v =>
         let (r, raised) = sd_to_signed truncate (8 * size_bytes sz) s.mxcsr (w2w v) in
         Next (write_sized ops sz d r s with
               <| mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (CvtSI2SS sz d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v =>
         let (ieee, r) = f32_from_int (fp_rounding s.mxcsr) (w2i (sign_extend sz v));
             dst = read_xmm ops s d in
         Next (write_xmm ops d (insert_lane 32 0 dst (w2w r)) s with
               <| mxcsr := s.mxcsr ‖ fp_exception_bits ieee F F;
                  rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (CvtSS2SI truncate sz d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else case read_vec ops s len 4 src of
       Fault k => Fault k
     | Next v =>
         let (r, raised) = fp_to_signed F truncate (8 * size_bytes sz) s.mxcsr (w2w v) in
         Next (write_sized ops sz d r s with
               <| mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (FpArithmetic fmt op d src) len s =
    execute_fp_arithmetic ops fmt op d src len s ∧
  execute_sse ops cpu u (FpApprox op scalar d src) len s =
    (case read_vec ops s len (if scalar then 4 else 16) src of
       Fault k => Fault k
     | Next v =>
         case fp_approx_result cpu op scalar (read_xmm ops s d) v of
           NONE => Fault Unsupported
         | SOME r => Next (write_xmm ops d r s with rip := s.rip + n2w len)) ∧
  execute_sse ops cpu u (FpConvert op d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else case read_vec ops s len (fp_convert_bytes op) src of
       Fault k => Fault k
     | Next v =>
         let (r, raised) = fp_convert_result op s.mxcsr (read_xmm ops s d) v in
           Next (write_xmm ops d r s with <| mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (CvtPD2DQ truncate d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else case read_aligned_xmm ops s len src of
       Fault k => Fault k
     | Next v =>
         let (r,raised) = fp_pd2dq_result truncate s.mxcsr v in
         Next (write_xmm ops d r s with
               <| mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_sse ops cpu u (CvtDQ2PD d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else case read_vec ops s len 8 src of
       Fault k => Fault k
     | Next v =>
         Next (write_xmm ops d (fp_dq2pd_result s.mxcsr v) s with rip := s.rip + n2w len)) ∧
  execute_sse ops cpu u (VecLoad aligned x a) len s =
    (let addr = address_of ops s len a in
       if aligned ∧ addr && 15w ≠ 0w then Fault Alignment
       else case load128 ops addr s of
              NONE => Fault Load
            | SOME v => Next (write_xmm ops x v s with rip := s.rip + n2w len)) ∧
  execute_sse ops cpu u (VecStore aligned a x) len s =
    (let addr = address_of ops s len a in
       if aligned ∧ addr && 15w ≠ 0w then Fault Alignment
       else next_rip len (store128 ops addr (read_xmm ops s x) s)) ∧
  execute_sse ops cpu u (VecMov d x) len s =
    Next (write_xmm ops d (read_xmm ops s x) s with rip := s.rip + n2w len) ∧
  execute_sse ops cpu u (Pbinop op d src) len s =
    (case read_vec ops s len (pbinop_bytes op) src of
       Next v => Next (write_xmm ops d (pbinop_result 128 op (read_xmm ops s d) v) s
                      with rip := s.rip + n2w len)
     | Fault f => Fault f) ∧
  execute_sse ops cpu u (PbinopImm op d src imm) len s =
    (case read_vec ops s len (pimm_bytes op) src of
       Next v =>
         Next (write_xmm ops d (pimm_result 128 op (read_xmm ops s d) v (vex_imm_src op src imm)) s
               with rip := s.rip + n2w len)
     | Fault f => Fault f) ∧
  execute_sse ops cpu u (PshiftImm op x imm) len s =
    Next (write_xmm ops x (pbinop_result 128 op (read_xmm ops s x) (w2w imm)) s
          with rip := s.rip + n2w len) ∧
  execute_sse ops cpu u (Pblendvb sz d src) len s =
    (case read_aligned_xmm ops s len src of
       Next v =>
         Next (write_xmm ops d (pblendvb 16 (read_xmm ops s d) v (blend_mask sz (read_xmm ops s 0w))) s
               with rip := s.rip + n2w len)
     | Fault f => Fault f) ∧
  execute_sse ops cpu u (Ptest d src) len s =
    (case read_aligned_xmm ops s len src of
       Next v => Next (s with <| flags := ptest_flags (read_xmm ops s d) v;
                                 rip := s.rip + n2w len |>)
     | Fault f => Fault f) ∧
  execute_sse ops cpu u (Pcmpstr lsz index d src imm) len s =
    (case read_vex_vec ops s len 16 src of
       Next (b, _) => Next (pcmpstr_result ops F lsz index d b imm len s)
     | Fault f => Fault f) ∧
  execute_sse ops cpu u (AesRound op d src) len s =
    (case read_aligned_xmm ops s len src of
       Next k => Next (write_xmm ops d (aes_round_result op (read_xmm ops s d) k) s
                      with rip := s.rip + n2w len)
     | Fault f => Fault f) ∧
  execute_sse ops cpu u (Pinsr sz x src imm) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v =>
         Next (write_xmm ops x (insert_lane (8 * size_bytes sz) (w2n imm MOD (16 DIV size_bytes sz))
                                  (read_xmm ops s x) (w2w v)) s
               with rip := s.rip + n2w len)) ∧
  execute_sse ops cpu u (Pextr sz dst x imm) len s =
    (let v = w2w (lane (8 * size_bytes sz) (w2n imm MOD (16 DIV size_bytes sz)) (read_xmm ops s x))
     in
       case dst of
         RmReg r => Next (write_reg ops r v s with rip := s.rip + n2w len)
       | _ => next_rip len (write_operand ops sz s len dst v)) ∧
  execute_sse ops cpu u (MovdXmm sz x src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v => Next (write_xmm ops x (w2w v) s with rip := s.rip + n2w len)) ∧
  execute_sse ops cpu u (Movmsk sz r x) len s =
    Next (write_reg ops r (movmsk_half sz (read_xmm ops s x)) s
          with rip := s.rip + n2w len) ∧
  execute_sse ops cpu u (Maskmov a32 seg x m) len s =
    (let off = read_reg ops s 7w && size_mask (addr_reg_size a32) in
       next_rip len (maskmov ops (segment_base seg s + off)
                       (read_xmm ops s x) (read_xmm ops s m) s))
End

Definition execute_avx_def:
  execute_avx ops (cpu:x86_cpu) (u:eflags) (VFpArith fmt op d v src) len s =
    execute_vfp ops (vfp_layout fmt) (INR (FpArith op)) d v src len s ∧
  execute_avx ops cpu u (VFpMinMax fmt op d v src) len s =
    execute_vfp ops (vfp_layout fmt) (INL (if op = VMin then FpMin else FpMax)) d v src len s ∧
  execute_avx ops cpu u (VFpCmp fmt d v src imm) len s =
    execute_vfp ops (vfp_layout fmt) (INL (FpCmp imm)) d v src len s ∧
  execute_avx ops cpu u (VFpRound fmt d v src imm) len s =
    execute_vfp ops (vfp_layout fmt) (INR (FpRound imm)) d v src len s ∧
  execute_avx ops cpu u (VFpHorizontal vl wide op d v src) len s =
    execute_vfp ops (vl, if wide then PD else PS) (INR (vfp_horizontal_op op)) d v src len s ∧
  execute_avx ops cpu u (VFpDot fmt d v src imm) len s =
    execute_vfp ops (vfp_dot_layout fmt) (INR (FpDot imm)) d v src len s ∧
  execute_avx ops cpu u (VFpApprox fmt op d v src) len s =
    (let (vl,scalar,bytes) = vfp_approx_layout fmt in
       case read_vex_vec ops s len bytes src of
         Fault k => Fault k
       | Next (lo,hi) =>
           case fp_approx_result cpu op scalar (read_xmm ops s v) lo of
             NONE => Fault Unsupported
           | SOME r =>
               if vl = V128 then Next (write_vex_vec ops V128 d r 0w s with rip := s.rip + n2w len)
               else
                 case fp_approx_result cpu op F 0w hi of
                   NONE => Fault Unsupported
                 | SOME rhi => Next (write_vex_vec ops V256 d r rhi s with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VCvtPH2PS vl d src) len s =
    execute_vcvtph2ps ops vl d src len s ∧
  execute_avx ops cpu u (VCvtPS2PH vl src dst imm) len s =
    execute_vcvtps2ph ops vl src dst imm len s ∧
  execute_avx ops cpu u (VFpConvert vl op d src) len s =
    execute_vfp_convert ops vl op d src len s ∧
  execute_avx ops cpu u (VFmaPacked vl wide op order d v src) len s =
    execute_vfma ops vl wide F (fma_signs op) order d v src len s ∧
  execute_avx ops cpu u (VFmaScalar wide op order d v src) len s =
    execute_vfma ops V128 wide T (fma_scalar_signs op) order d v src len s ∧
  execute_avx ops cpu u (VFpConvertScalar widen d v src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else
       let op = if widen then CvtSS2SD else CvtSD2SS in
         case read_vex_vec ops s len (fp_convert_bytes op) src of
           Fault k => Fault k
         | Next (lo,_) =>
             let (r,raised) = fp_convert_result op s.mxcsr (read_xmm ops s v) lo in
               Next (write_vfp ops V128 d r 0w raised len s)) ∧
  execute_avx ops cpu u (VCvtSI2Fp wide int64 d v src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else
       let sz = if int64 then S64 else S32 in
         case read_operand ops sz s len src of
           NONE => Fault Load
         | SOME n =>
             let (ieee,r) = fp_from_integer wide (fp_rounding s.mxcsr) (w2i (sign_extend sz n));
                 dst = insert_lane (if wide then 64 else 32) 0 (read_xmm ops s v) (w2w r)
             in Next (write_vfp ops V128 d dst 0w (fp_exception_bits ieee F F) len s)) ∧
  execute_avx ops cpu u (VCvtFp2SI wide int64 truncate d src) len s =
    (if ¬fp_masked s.mxcsr then Fault Unsupported
     else
       let sz = if int64 then S64 else S32 in
         case read_vex_vec ops s len (if wide then 8 else 4) src of
           Fault k => Fault k
         | Next (lo,_) =>
             let (r,raised) = fp_to_signed wide truncate (8 * size_bytes sz) s.mxcsr (w2w lo) in
               Next (write_sized ops sz d r s with <| mxcsr := s.mxcsr ‖ raised; rip := s.rip + n2w len |>)) ∧
  execute_avx ops cpu u (VPbinop vl op d v src) len s =
    (if vl = V256 ∧ vex_pbinop_xmm op then Fault Unsupported
     else case read_vex_vec ops s len (vex_pbinop_bytes vl op) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (write_vex_vec ops vl d
                 (pbinop_result 128 op (read_xmm ops s v) lo)
                 (pbinop_result 128 op (read_ymmh ops s v) (vex_pbinop_high op lo hi)) s
               with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VPbinopImm vl op d v src imm) len s =
    (if vl = V256 ∧ vex_pimm_xmm op then Fault Unsupported
     else case read_vex_vec ops s len (if vl = V128 then pimm_bytes op else 32) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (write_vex_vec ops vl d
                 (pimm_result 128 op (read_xmm ops s v) lo (vex_imm_src op src imm))
                 (pimm_result 128 op (read_ymmh ops s v) hi (vex_high_imm op imm)) s
               with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VPshiftImm vl sh d src imm) len s =
    (let op = packed_shift_op sh in
       Next (write_vex_vec ops vl d (pbinop_result 128 op (read_xmm ops s src) (w2w imm))
                                    (pbinop_result 128 op (read_ymmh ops s src) (w2w imm)) s
             with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VBlendv vl sz d v src m) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (write_vex_vec ops vl d (pblendvb 16 (read_xmm ops s v) lo (blend_mask sz (read_xmm ops s m)))
                                      (pblendvb 16 (read_ymmh ops s v) hi (blend_mask sz (read_ymmh ops s m))) s
               with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VPtest vl d src) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (s with <| flags := vptest_flags vl (read_xmm ops s d) (read_ymmh ops s d) lo hi;
                         rip := s.rip + n2w len |>)) ∧
  execute_avx ops cpu u (VMovmsk sz r x) len s =
    (let lo = movmsk_half sz (read_xmm ops s x);
         hi = movmsk_half sz (read_ymmh ops s x) in
       Next (write_reg ops r (lo ‖ (hi << (16 DIV size_bytes sz))) s
             with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VMaskmovdqu dst x m) len s =
    (let a = address_of ops s len dst in
       if access_ok ops Write 16 s a then
         Next (write_masked_bytes ops 16 a (read_xmm ops s x) (read_xmm ops s m) s
               with rip := s.rip + n2w len)
       else Fault Store) ∧
  execute_avx ops cpu u (VPerm2 d v src imm) len s =
    (case read_vex_vec ops s len 32 src of
       Fault f => Fault f
     | Next (lo, hi) =>
         let a = read_xmm ops s v; b = read_ymmh ops s v in
           next_rip len (Next (write_vex_vec ops V256 d
             (vperm2_half imm a b lo hi) (vperm2_half (imm >>> 4) a b lo hi) s))) ∧
  execute_avx ops cpu u (VPerm32 d v src) len s =
    (case read_vex_vec ops s len 32 src of
       Fault f => Fault f
     | Next (lo, hi) =>
         next_rip len (Next (write_vex_vec ops V256 d
           (vperm32_half 4 (read_xmm ops s v) lo hi)
           (vperm32_half 4 (read_ymmh ops s v) lo hi) s))) ∧
  execute_avx ops cpu u (VPerm64 d src imm) len s =
    (case read_vex_vec ops s len 32 src of
       Fault f => Fault f
     | Next (lo, hi) =>
         next_rip len (Next (write_vex_vec ops V256 d
           (vperm64_half imm lo hi) (vperm64_half (imm >>> 4) lo hi) s))) ∧
  execute_avx ops cpu u (VPermil vl width d v src) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         next_rip len (Next (write_vex_vec ops vl d
           (vpermil_half width (read_xmm ops s v) lo)
           (vpermil_half width (read_ymmh ops s v) hi) s))) ∧
  execute_avx ops cpu u (VPermilImm vl width d src imm) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         next_rip len (Next (write_vex_vec ops vl d
           (vpermil_imm_half width F lo imm) (vpermil_imm_half width T hi imm) s))) ∧
  execute_avx ops cpu u (VBroadcast vl width d src) len s =
    (case read_vex_vec ops s len (broadcast_bytes width) src of
       Fault f => Fault f
     | Next (lo, _) =>
         let x = broadcast_half width lo in
           next_rip len (Next (write_vex_vec ops vl d x x s))) ∧
  execute_avx ops cpu u (VBroadcast128 d a) len s =
    (case load128 ops (address_of ops s len a) s of
       NONE => Fault Load
     | SOME x => next_rip len (Next (write_vex_vec ops V256 d x x s))) ∧
  execute_avx ops cpu u (VInsert128 d v src imm) len s =
    (case read_vex_vec ops s len 16 src of
       Fault f => Fault f
     | Next (x, _) =>
         let high = word_bit 0 imm in
           next_rip len (Next (write_vex_vec ops V256 d
             (if high then read_xmm ops s v else x)
             (if high then x else read_ymmh ops s v) s))) ∧
  execute_avx ops cpu u (VExtract128 dst v imm) len s =
    (let x = if word_bit 0 imm then read_ymmh ops s v else read_xmm ops s v in
       case dst of
         RmReg d => next_rip len (Next (write_vex_vec ops V128 d x 0w s))
       | RmMem a => next_rip len (store128 ops (address_of ops s len a) x s)
       | RmHigh _ => Fault Unsupported) ∧
  execute_avx ops cpu u (VShiftVar vl sh d v src) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         next_rip len (Next (write_vex_vec ops vl d
           (vshift_half sh (read_xmm ops s v) lo)
           (vshift_half sh (read_ymmh ops s v) hi) s))) ∧
  execute_avx ops cpu u (VPblendd vl d v src imm) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         next_rip len (Next (write_vex_vec ops vl d
           (blend_lanes 32 4 (read_xmm ops s v) lo imm)
           (blend_lanes 32 4 (read_ymmh ops s v) hi (imm >>> 4)) s))) ∧
  execute_avx ops cpu u (VTest vl width v src) len s =
    (case read_vex_vec ops s len (vex_bytes vl) src of
       Fault f => Fault f
     | Next (lo, hi) =>
         Next (s with <| flags := vtest_flags vl width (read_xmm ops s v) (read_ymmh ops s v) lo hi;
                         rip := s.rip + n2w len |>)) ∧
  (* The AMD APM permits faults on masked-off lanes. Require access to the
     whole operand and preserve the old bytes of unselected store lanes. *)
  execute_avx ops cpu u (VMaskLoad vl width d m a) len s =
    (case read_vex_vec ops s len (vex_bytes vl) (RmMem a) of
       Fault f => Fault f
     | Next (lo, hi) =>
         next_rip len (Next (write_vex_vec ops vl d
           (vmask_merge width 0w lo (read_xmm ops s m))
           (vmask_merge width 0w hi (read_ymmh ops s m)) s))) ∧
  execute_avx ops cpu u (VMaskStore vl width a m v) len s =
    (case read_vex_vec ops s len (vex_bytes vl) (RmMem a) of
       Fault _ => Fault Store
     | Next (lo, hi) =>
         next_rip len (store_vex_vec ops vl (address_of ops s len a)
           (vmask_merge width lo (read_xmm ops s v) (read_xmm ops s m))
           (vmask_merge width hi (read_ymmh ops s v) (read_ymmh ops s m)) s)) ∧
  execute_avx ops cpu u (VGather shape d a m) len s =
    (case read_gather ops s shape a d m of
       NONE => Fault Load
     | SOME v =>
         Next (write_vex_vec ops V128 m 0w 0w
                 (write_vex_vec ops V256 d (w2w v) (w2w (v >>> 128)) s)
                 with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VVecLoad vl aligned d a) len s =
    (if aligned ∧ ¬vex_aligned vl (address_of ops s len a) then Fault Alignment
     else case read_vex_vec ops s len (vex_bytes vl) (RmMem a) of
            Next (lo, hi) => Next (write_vex_vec ops vl d lo hi s with rip := s.rip + n2w len)
          | Fault f => Fault f) ∧
  execute_avx ops cpu u (VVecStore vl aligned a x) len s =
    (let addr = address_of ops s len a in
       if aligned ∧ ¬vex_aligned vl addr then Fault Alignment
       else next_rip len (store_vex_vec ops vl addr (read_xmm ops s x) (read_ymmh ops s x) s)) ∧
  execute_avx ops cpu u (VVecMov vl d x) len s =
    Next (write_vex_vec ops vl d (read_xmm ops s x) (read_ymmh ops s x) s with rip := s.rip + n2w len) ∧
  execute_avx ops cpu u (VMovdXmm sz d src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v => Next (write_vex_vec ops V128 d (w2w v) 0w s with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u (VPinsr sz d v src imm) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME x =>
         Next (write_vex_vec ops V128 d
                 (insert_lane (8 * size_bytes sz) (w2n imm MOD (16 DIV size_bytes sz))
                    (read_xmm ops s v) (w2w x)) 0w s
               with rip := s.rip + n2w len)) ∧
  execute_avx ops cpu u Vzeroupper len s =
    Next (s with <| ymmh := zero_vec_regs ops 16 s.ymmh; zmmh := ops.zero_zmmh;
                    rip := s.rip + n2w len |>) ∧
  execute_avx ops cpu u Vzeroall len s =
    Next (s with <| xmm := zero_vec_regs ops 16 s.xmm; ymmh := zero_vec_regs ops 16 s.ymmh;
                    zmmh := ops.zero_zmmh; rip := s.rip + n2w len |>) ∧
  execute_avx ops cpu u (VPcmpstr lengths index d src imm) len s =
    (case read_vex_vec ops s len 16 src of
       Next (b, _) => Next (pcmpstr_result ops T (vstr_size lengths) index d b imm len s)
     | Fault f => Fault f)
End

Datatype:
  evex_lane_op = EvexCopy | EvexIntAdd | EvexFpAdd
End

Definition evex_mask_bits_def:
  evex_mask_bits ops s EvexUnmasked = (-1w:word64) ∧
  evex_mask_bits ops s (EvexMerge k) = read_opmask ops s k ∧
  evex_mask_bits ops s (EvexZero k) = read_opmask ops s k
End

Definition evex_broadcast_def:
  evex_broadcast (EvexBroadcast _) = T ∧
  evex_broadcast (EvexMem _) = F ∧
  evex_broadcast (EvexReg _) = F
End

Definition evex_lane_def:
  evex_lane bytes n (v:512 word) : word64 =
    let w = w2w (v >>> (8 * bytes * n)) in
    if bytes = 4 then (w && 0xFFFFFFFFw) else w
End

Definition evex_pack_lane_def:
  evex_pack_lane bytes n (v:word64) : 512 word =
    w2w (if bytes = 4 then v && 0xFFFFFFFFw else v) << (8 * bytes * n)
End

Definition evex_lane_result_def:
  evex_lane_result EvexCopy wide mxcsr (a:word64) b = (b,0w:word32) ∧
  evex_lane_result EvexIntAdd wide mxcsr a b = (a + b,0w) ∧
  evex_lane_result EvexFpAdd wide mxcsr a b =
    let (v, flags) = fp_arith_lane wide AddSD mxcsr a b in
    (* An exact subnormal sum also raises unmasked underflow. *)
    (v, if ¬word_bit 11 mxcsr ∧ fp_float_subnormal wide v then flags ‖ 16w else flags)
End

Definition evex_lanes_def:
  evex_lanes 0 op wide mxcsr mask broadcast (a:512 word) b old = (0w:512 word,0w:word32) ∧
  evex_lanes (SUC n) op wide mxcsr mask broadcast a b old =
    let bytes = evex_element_bytes wide;
        (v,raised) = evex_lanes n op wide mxcsr mask broadcast a b old;
        (lane,flags) =
          if word_bit n (mask:word64) then
            evex_lane_result op wide mxcsr (evex_lane bytes n a)
              (evex_lane bytes (if broadcast then 0 else n) b)
          else (evex_lane bytes n old,0w)
    in (v ‖ evex_pack_lane bytes n lane, raised ‖ flags)
End

Definition evex_mem_ok_def:
  evex_mem_ok ops k bytes 0 (mask:word64) a s = T ∧
  evex_mem_ok ops k bytes (SUC n) mask a s =
    ((word_bit n mask ⇒ access_ok ops k bytes s (a + n2w (n * bytes))) ∧
     evex_mem_ok ops k bytes n mask a s)
End

Definition evex_load_lanes_def:
  evex_load_lanes ops bytes 0 (mask:word64) a s = (0w:512 word) ∧
  evex_load_lanes ops bytes (SUC n) mask a s =
    let v = evex_load_lanes ops bytes n mask a s in
    if word_bit n mask then
      v ‖ evex_pack_lane bytes n (le_word (read_bytes ops bytes s (a + n2w (n * bytes))))
    else v
End

Definition evex_store_lanes_def:
  evex_store_lanes ops 0 (mask:word64) a (v:512 word) s = s ∧
  evex_store_lanes ops (SUC n) mask a v s =
    let t = evex_store_lanes ops n mask a v s in
    if word_bit n mask then
      write_bytes ops (le_bytes 4 (evex_lane 4 n v)) (a + n2w (n * 4)) t
    else t
End

Definition evex_has_active_lane_def:
  evex_has_active_lane n (mask:word64) ⇔ mask && ((1w << n) - 1w) ≠ 0w
End

Definition evex_read_def:
  evex_read ops s len w bytes aligned (mask:word64) (EvexReg r) = Next (read_zmm ops s r) ∧
  evex_read ops s len w bytes aligned mask (EvexMem addr) =
    (let a = address_of ops s len addr;
         n = evex_bytes w DIV bytes in
     if aligned ∧ w2n a MOD evex_bytes w ≠ 0 ∧ evex_has_active_lane n mask then
       Fault Alignment
     else if evex_mem_ok ops Read bytes n mask a s then
       Next (evex_load_lanes ops bytes n mask a s)
     else Fault Load) ∧
  evex_read ops s len w bytes aligned mask (EvexBroadcast addr) =
    (if evex_has_active_lane (evex_bytes w DIV bytes) mask then
       (case load ops bytes (address_of ops s len addr) s of
          NONE => Fault Load
        | SOME b => Next (w2w b))
     else Next 0w)
End

Definition evex_merge_base_def:
  evex_merge_base ops s d (EvexMerge _) = read_zmm ops s d ∧
  evex_merge_base ops s d (EvexZero _) = 0w ∧
  evex_merge_base ops s d EvexUnmasked = 0w
End

Definition evex_mxcsr_def:
  evex_mxcsr m NONE = (m:word32) ∧
  evex_mxcsr m (SOME (rc:word2)) = (m && ¬0x6000w) ‖ (w2w rc << 13)
End

Definition evex_finish_def:
  evex_finish ops d sae len (v,raised) s =
    if ¬sae ∧ raised && ¬(s.mxcsr >>> 7) ≠ 0w then Fault Unsupported
    else
      Next (write_zmm ops d v s with
              <| rip := s.rip + n2w len;
                 mxcsr := if sae then s.mxcsr else s.mxcsr ‖ raised |>)
End

Definition evex_execute_vec_def:
  evex_execute_vec ops op w wide aligned rc pred d v src len s =
    let bytes = evex_element_bytes wide;
        mask = evex_mask_bits ops s pred
    in
      case evex_read ops s len w bytes aligned mask src of
        Fault f => Fault f
      | Next b =>
          let a = if op = EvexCopy then 0w else read_zmm ops s v;
              old = evex_merge_base ops s d pred;
              m = evex_mxcsr s.mxcsr rc
          in evex_finish ops d (IS_SOME rc) len
               (evex_lanes (evex_bytes w DIV bytes) op wide m mask (evex_broadcast src) a b old) s
End

Definition k_binary_result_def:
  k_binary_result op sz (x:word64) (y:word64) =
    let n = 4 * size_bytes sz in
      case op of
        KAnd => x && y
      | KAndN => ¬x && y
      | KOr => x ‖ y
      | KXnor => ¬(x ⊕ y)
      | KXor => x ⊕ y
      | KAdd => x + y
      | KUnpack => (x << n) ‖ (y && ((1w << n) - 1w))
End

Definition k_test_flags_def:
  k_test_flags or_test sz (x:word64) y =
    let m = size_mask sz; a = x && m; b = y && m in
      <| CF := (if or_test then a ‖ b = m else ¬a && b = 0w);
         ZF := (if or_test then a ‖ b = 0w else a && b = 0w);
         PF := F; AF := F; SF := F; OF := F |>
End

Definition execute_avx512_def:
  execute_avx512 ops (EvexAddI w wide pred d v src) len s =
    evex_execute_vec ops EvexIntAdd w wide F NONE pred d v src len s ∧
  execute_avx512 ops (EvexAddF w wide pred d v src) len s =
    evex_execute_vec ops EvexFpAdd w wide F NONE pred d v src len s ∧
  execute_avx512 ops (EvexAddER wide pred d v r rc) len s =
    evex_execute_vec ops EvexFpAdd Evex512 wide F (SOME rc) pred d v (EvexReg r) len s ∧
  execute_avx512 ops (EvexMove w aligned pred d src) len s =
    evex_execute_vec ops EvexCopy w F aligned NONE pred d 0w src len s ∧
  execute_avx512 ops (EvexStore w aligned pred addr r) len s =
    (let a = address_of ops s len addr;
         n = evex_bytes w DIV 4;
         mask = evex_mask_bits ops s pred
     in if aligned ∧ w2n a MOD evex_bytes w ≠ 0 ∧ evex_has_active_lane n mask then
          Fault Alignment
        else if evex_mem_ok ops Write 4 n mask a s then
          Next (evex_store_lanes ops n mask a (read_zmm ops s r) s with rip := s.rip + n2w len)
        else Fault Store) ∧
  execute_avx512 ops (KMove sz d r) len s =
    next_rip len (Next (write_opmask ops d (read_opmask ops s r && size_mask sz) s)) ∧
  execute_avx512 ops (KLoad sz d src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v => next_rip len (Next (write_opmask ops d v s))) ∧
  execute_avx512 ops (KStore sz dst k) len s =
    (let width = case dst of RmMem _ => sz | _ => if sz = S64 then S64 else S32 in
       next_rip len (write_operand ops width s len dst (read_opmask ops s k && size_mask sz))) ∧
  execute_avx512 ops (KBinary op sz d v r) len s =
    (let x = read_opmask ops s v; y = read_opmask ops s r in
       next_rip len (Next (write_opmask ops d (k_binary_result op sz x y && size_mask sz) s))) ∧
  execute_avx512 ops (KNot sz d r) len s =
    next_rip len (Next (write_opmask ops d (¬read_opmask ops s r && size_mask sz) s)) ∧
  execute_avx512 ops (KShift left sz d r imm) len s =
    (let mask = size_mask sz;
         x = read_opmask ops s r && mask;
         count = w2n imm
     in next_rip len (Next (write_opmask ops d (if left then (x << count) && mask else x >>> count) s))) ∧
  execute_avx512 ops (KTest or_test sz a b) len s =
    Next (s with <| flags := k_test_flags or_test sz (read_opmask ops s a) (read_opmask ops s b);
                    rip := s.rip + n2w len |>)
End

Definition execute_with_dispatch_def:
  execute_with ops cpu u (MovImm sz d imm) len s =
    next_rip len (write_operand ops sz s len d (imm && size_mask sz)) ∧
  execute_with ops cpu u (Mov sz d src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v => next_rip len (write_operand ops sz s len d v)) ∧
  execute_with ops cpu u (Binop op sz d src) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         case read_operand ops sz s len src of
           NONE => Fault Load
         | SOME b =>
             let (v, f) = binop_result u s.flags.CF sz op a b in
               next_rip len (if writes_result op then write_operand ops sz (s with flags := f) len d v
                             else Next (s with flags := f))) ∧
  execute_with ops cpu u (BinopImm op sz d imm) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let (v, f) = binop_result u s.flags.CF sz op a (imm && size_mask sz) in
           next_rip len (if writes_result op then write_operand ops sz (s with flags := f) len d v
                         else Next (s with flags := f))) ∧
  execute_with ops cpu u (Movx signed dsz ssz r src) len s =
    (case read_operand ops ssz s len src of
       NONE => Fault Load
     | SOME v =>
         Next (write_sized ops dsz r ((if signed then sign_extend ssz v else v) && size_mask dsz) s
               with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Cbw sz) len s =
    (let h = (case sz of S16 => S8 | S32 => S16 | _ => S32) in
       Next (write_sized ops sz 0w (sign_extend h (read_reg ops s 0w) && size_mask sz) s
             with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Cwd sz) len s =
    Next (write_sized ops sz 2w (if sign_bit sz (read_reg ops s 0w) then size_mask sz else 0w) s
          with rip := s.rip + n2w len) ∧
  execute_with ops cpu u (Lea sz r a) len s =
    Next (write_sized ops sz r (address_of ops s len (address_offset a) && size_mask sz) s
          with rip := s.rip + n2w len) ∧
  execute_with ops cpu u (Not sz d) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a => next_rip len (write_operand ops sz s len d (¬a && size_mask sz))) ∧
  execute_with ops cpu u (Neg sz d) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let (v, f) = binop_result u F sz SUB 0w a in
           next_rip len (write_operand ops sz (s with flags := f) len d v)) ∧
  execute_with ops cpu u (Inc sz d) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let (v, f) = binop_result u F sz ADD a 1w in
           next_rip len (write_operand ops sz (s with flags := (f with CF := s.flags.CF)) len d v)) ∧
  execute_with ops cpu u (Dec sz d) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let (v, f) = binop_result u F sz SUB a 1w in
           next_rip len (write_operand ops sz (s with flags := (f with CF := s.flags.CF)) len d v)) ∧
  execute_with ops cpu u (Shift op sz d count) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let c = (case count of SOME c => c | NONE => w2w (read_reg ops s 1w));
             (v, f) = shift_result u s.flags sz op a c
         in
           next_rip len (write_operand ops sz (s with flags := f) len d v)) ∧
  execute_with ops cpu u (Rotate op sz d count) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let c = (case count of SOME c => c | NONE => w2w (read_reg ops s 1w));
             (v, f) = rotate_result u s.flags op sz a c
         in
           next_rip len (write_operand ops sz (s with flags := f) len d v)) ∧
  execute_with ops cpu u (Imul sz r src imm) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME b =>
         let a = (case imm of SOME v => v | NONE => read_reg ops s r) && size_mask sz;
             (v, f) = imul_result u sz a b
         in
           Next (write_sized ops sz r v s with <| flags := f; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (MulWide signed sz src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME b =>
         let (hi, lo, f) = mul_wide u signed sz (read_reg ops s 0w && size_mask sz) b;
             t = (if sz = S8 then write_sized ops S16 0w ((hi << 8) ‖ lo) s
                  else write_sized ops sz 2w hi (write_sized ops sz 0w lo s))
         in
           Next (t with <| flags := f; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Div signed sz src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME d =>
         let a = read_reg ops s 0w;
             hi = (if sz = S8 then a >>> 8 else read_reg ops s 2w)
         in
           case div_result signed sz hi a d of
             NONE => Fault Divide
           | SOME (q, r) =>
               let t = (if sz = S8 then write_sized ops S16 0w ((r << 8) ‖ q) s
                        else write_sized ops sz 2w r (write_sized ops sz 0w q s))
               in
                 Next (t with <| flags := u; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (ShiftDouble left sz d src count) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let c = (case count of SOME c => c | NONE => w2w (read_reg ops s 1w)) in
           if sz = S16 ∧ 16 < w2n (c && 31w) then
             (case cpu.shld16_over left (w2w a) (w2w (read_reg ops s src)) (c && 31w) of
                NONE => Fault Unsupported
              | SOME v => next_rip len
                  (write_operand ops S16 (s with flags := u) len d (w2w v)))
           else
             let (v, f) = shift_double_result u s.flags left sz a
                            (read_reg ops s src && size_mask sz) c
             in
               next_rip len (write_operand ops sz (s with flags := f) len d v)) ∧
  execute_with ops cpu u (Bswap sz r) len s =
    (if sz = S16 then
       case cpu.bswap16 (w2w (read_reg ops s r)) of
         NONE => Fault Unsupported
       | SOME v => Next (write_sized ops S16 r (w2w v) s with rip := s.rip + n2w len)
     else Next (write_sized ops sz r (byte_swap (size_bytes sz) (read_reg ops s r)) s
                with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Xchg sz a b) len s =
    (case read_operand ops sz s len a of
       NONE => Fault Load
     | SOME va =>
         case read_operand ops sz s len b of
           NONE => Fault Load
         | SOME vb =>
             case write_operand ops sz s len a vb of
               Next t => next_rip len (write_operand ops sz t len b va)
             | Fault f => Fault f) ∧
  execute_with ops cpu u (PauseRexB sz) len s =
    (case cpu.pause_rexb of
       NONE => Fault Unsupported
     | SOME pause =>
         next_rip len (Next
           (if pause then s
            else write_sized ops sz 8w (read_reg ops s 0w)
                   (write_sized ops sz 0w (read_reg ops s 8w) s)))) ∧
  execute_with ops cpu u (Xadd sz d src) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         case read_operand ops sz s len src of
           NONE => Fault Load
         | SOME b =>
             let (v, f) = binop_result u F sz ADD a b; s' = s with flags := f in
               (* A memory destination is stored first, at the address its
                  registers give before the source register changes; a
                  register destination is written last, so that XADD r, r
                  leaves the sum. *)
               case d of
                 RmMem _ =>
                   (case write_operand ops sz s' len d v of
                      Next t => next_rip len (write_operand ops sz t len src a)
                    | Fault e => Fault e)
               | _ =>
                   (case write_operand ops sz s' len src a of
                      Next t => next_rip len (write_operand ops sz t len d v)
                    | Fault e => Fault e)) ∧
  execute_with ops cpu u (Cmpxchg sz d src) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         case read_operand ops sz s len src of
           NONE => Fault Load
         | SOME b =>
             let acc = read_reg ops s 0w && size_mask sz;
                 f = SND (binop_result u F sz CMP acc a)
             in
               if acc = a then next_rip len (write_operand ops sz (s with flags := f) len d b)
               else
                 (* On failure only a memory destination is written (back);
                    a register keeps its upper half. *)
                 case (case d of
                         RmMem _ => write_operand ops sz (s with flags := f) len d a
                       | _ => Next (s with flags := f)) of
                   Next t => Next (write_sized ops sz 0w a t with rip := s.rip + n2w len)
                 | Fault e => Fault e) ∧
  execute_with ops cpu u (Cmpxchg2 wide m) len s =
    (let addr = address_of ops s len m;
         lo = read_reg ops s 0w; hi = read_reg ops s 2w
     in
       if wide then
         if addr && 15w ≠ 0w then Fault Alignment
         else
           case load128 ops addr s of
             NONE => Fault Load
           | SOME v =>
               let same = (v = (w2w hi << 64) ‖ w2w lo) in
                 case store128 ops addr
                        (if same then (w2w (read_reg ops s 1w) << 64) ‖ w2w (read_reg ops s 3w) else v) s of
                   Fault f => Fault f
                 | Next t =>
                     let t = (if same then t else write_reg ops 2w (w2w (v >>> 64)) (write_reg ops 0w (w2w v) t)) in
                       Next (t with <| flags := t.flags with ZF := same; rip := s.rip + n2w len |>)
       else
         case load ops 8 addr s of
           NONE => Fault Load
         | SOME v =>
             let same = (v = (hi << 32) ‖ (lo && 0xFFFFFFFFw)) in
               case store ops 8 addr
                      (if same then (read_reg ops s 1w << 32) ‖ (read_reg ops s 3w && 0xFFFFFFFFw) else v) s of
                 Fault f => Fault f
               | Next t =>
                   let t = (if same then t else write_reg ops 2w (v >>> 32) (write_reg ops 0w (v && 0xFFFFFFFFw) t)) in
                     Next (t with <| flags := t.flags with ZF := same; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Bt op sz d r) len s =
    (let off = read_reg ops s r && size_mask sz;
         i = w2n off MOD (8 * size_bytes sz);
         m = (case d of
                RmMem a => RmMem (add_address_disp a (bit_base sz off))
              | _ => d)
     in
       case read_operand ops sz s len m of
         NONE => Fault Load
       | SOME a =>
           let f = u with <| CF := word_bit i a; ZF := s.flags.ZF |> in
             if op = BT then Next (s with <| flags := f; rip := s.rip + n2w len |>)
             else next_rip len (write_operand ops sz (s with flags := f) len m (bt_result op a i))) ∧
  execute_with ops cpu u (BtImm op sz d imm) len s =
    (case read_operand ops sz s len d of
       NONE => Fault Load
     | SOME a =>
         let i = w2n imm MOD (8 * size_bytes sz);
             f = u with <| CF := word_bit i a; ZF := s.flags.ZF |>
         in
           if op = BT then Next (s with <| flags := f; rip := s.rip + n2w len |>)
           else next_rip len (write_operand ops sz (s with flags := f) len d (bt_result op a i))) ∧
  execute_with ops cpu u (BitScan rev sz r src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME a =>
         let n = 8 * size_bytes sz in
           if a = 0w then
             (case cpu.bit_scan_zero rev sz (read_reg ops s r) of
                NONE => Fault Unsupported
              | SOME v =>
                  Next (write_reg ops r v s with
                        <| flags := u with ZF := T; rip := s.rip + n2w len |>))
           else
             Next (write_sized ops sz r
                     (n2w (if rev then n - 1 - leading_zeros n a else trailing_zeros n a)) s
                   with <| flags := u with ZF := F; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (BitCount op sz r src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME a =>
         let (v, f) = bit_count_result u op (8 * size_bytes sz) a in
           Next (write_sized ops sz r v s with <| flags := f; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Adx overflow sz r src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME b =>
         let c = (if overflow then s.flags.OF else s.flags.CF);
             (v, carry) = adx_result c sz (read_reg ops s r && size_mask sz) b;
             f = (if overflow then s.flags with OF := carry else s.flags with CF := carry)
         in
           Next (write_sized ops sz r v s with <| flags := f; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Movbe sz d src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v => next_rip len (write_operand ops sz s len d (byte_swap (size_bytes sz) v))) ∧
  execute_with ops cpu u (Crc32 sz r src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v =>
         Next (write_reg ops r (w2w (crc32c_bits (8 * size_bytes sz) (w2w (read_reg ops s r)) v)) s
               with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Cmov cc sz r src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v =>
         Next (write_sized ops sz r (if condition cc s.flags then v else read_reg ops s r) s
               with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Setcc cc d) len s =
    next_rip len (write_operand ops S8 s len d (if condition cc s.flags then 1w else 0w)) ∧
  execute_with ops cpu u (Mulx sz hi lo src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME b =>
         let (h, l, f) = mul_wide u F sz (read_reg ops s 2w && size_mask sz) b in
           Next (write_sized ops sz hi h (write_sized ops sz lo l s) with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Rorx sz d src imm) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME a =>
         Next (write_sized ops sz d (FST (rotate_result u s.flags ROR sz a imm)) s
               with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (ShiftX op sz d src cnt) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME a =>
         Next (write_sized ops sz d (FST (shift_result u s.flags sz op a (w2w (read_reg ops s cnt)))) s
               with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Andn sz d a src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME b =>
         let r = ¬read_reg ops s a && b in
           Next (write_sized ops sz d r s with <| flags := bmi_flags u sz F r; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Bzhi sz d src n) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME a =>
         let (r, cf) = bzhi_result sz a (w2w (read_reg ops s n)) in
           Next (write_sized ops sz d r s with <| flags := bmi_flags u sz cf r; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Bls op sz d src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME a =>
         let (r, cf) = bls_result op sz a in
           Next (write_sized ops sz d r s with <| flags := bmi_flags u sz cf r; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Pdep op sz d a src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME mask =>
         Next (write_sized ops sz d (pdep_result op sz (read_reg ops s a && size_mask sz) mask) s
               with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Bextr sz d src c) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME a =>
         let r = bextr_result a (read_reg ops s c && size_mask sz) in
           Next (write_sized ops sz d r s with <| flags := bextr_flags u r; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (Push sz src) len s =
    (case read_operand ops sz s len src of
       NONE => Fault Load
     | SOME v => next_rip len (push ops sz v s)) ∧
  execute_with ops cpu u (PushImm sz v) len s = next_rip len (push ops sz v s) ∧
  execute_with ops cpu u (Pop sz d) len s =
    (let sp = read_reg ops s 4w in
       case load ops (size_bytes sz) sp s of
         NONE => Fault Load
       | SOME v =>
           next_rip len (write_operand ops sz (write_reg ops 4w (sp + n2w (size_bytes sz)) s) len d v)) ∧
  execute_with ops cpu u (Pushf sz) len s = next_rip len (push ops sz (flags_word s.flags s.df) s) ∧
  execute_with ops cpu u (Popf sz) len s =
    (let sp = read_reg ops s 4w in
       case load ops (size_bytes sz) sp s of
         NONE => Fault Load
       | SOME v =>
           if v && 0x244100w ≠ 0w then Fault Unsupported
           else
             Next (write_reg ops 4w (sp + n2w (size_bytes sz)) s
                   with <| flags := word_flags v; df := word_bit 10 v; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u Lahf len s =
    next_rip len (write_operand ops S8 s len (RmHigh 0w) (flags_word s.flags s.df && 0xFFw)) ∧
  execute_with ops cpu u Sahf len s =
    (let v = (read_reg ops s 0w >>> 8) && 0xFFw ‖ (if s.flags.OF then 0x800w else 0w) in
       Next (s with <| flags := word_flags v; rip := s.rip + n2w len |>)) ∧
  execute_with ops cpu u (FlagOp op) len s =
    Next ((case op of
             CLC => s with flags := s.flags with CF := F
           | STC => s with flags := s.flags with CF := T
           | CMC => s with flags := s.flags with CF := ¬s.flags.CF
           | CLD => s with df := F
           | STD => s with df := T) with rip := s.rip + n2w len) ∧
  execute_with ops cpu u (Leave sz) len s =
    (let sp = read_reg ops s 5w in
       case load ops (size_bytes sz) sp s of
         NONE => Fault Load
       | SOME v =>
           Next (write_sized ops sz 5w v (write_reg ops 4w (sp + n2w (size_bytes sz)) s)
                 with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (Enter sz alloc level) len s =
    (let fp = read_reg ops s 5w; l = w2n level MOD 32 in
       case push ops sz fp s of
         Fault f => Fault f
       | Next t =>
           let frame = read_reg ops t 4w in
             case (if l = 0 then Next t
                   else case enter_frames ops sz (l - 1) fp t of
                          Next t' => push ops sz frame t'
                        | Fault f => Fault f) of
               Fault f => Fault f
             | Next t' =>
                 let sp = read_reg ops t' 4w - w2w alloc in
                   (* ENTER faults if a write at the final stack pointer would. *)
                   if access_ok ops Write (size_bytes sz) t' sp then
                     Next (write_reg ops 4w sp (write_sized ops sz 5w frame t')
                           with rip := s.rip + n2w len)
                   else Fault Store) ∧
  execute_with ops cpu u (Call d) len s =
    (let ret = s.rip + n2w len in
       case push ops S64 ret s of
         Next t => Next (t with rip := ret + d)
       | Fault f => Fault f) ∧
  execute_with ops cpu u (CallInd src) len s =
    (case read_operand ops S64 s len src of
       NONE => Fault Load
     | SOME target =>
         case push ops S64 (s.rip + n2w len) s of
           Next t => Next (t with rip := target)
         | Fault f => Fault f) ∧
  execute_with ops cpu u (Jcc cc d) len s =
    Next (s with rip := s.rip + n2w len + (if condition cc s.flags then d else 0w)) ∧
  execute_with ops cpu u (Jmp d) len s = Next (s with rip := s.rip + n2w len + d) ∧
  execute_with ops cpu u (JmpInd src) len s =
    (case read_operand ops S64 s len src of
       NONE => Fault Load
     | SOME target => Next (s with rip := target)) ∧
  execute_with ops cpu u (Loop a32 op d) len s =
    (let asz = addr_reg_size a32; c = read_reg ops s 1w && size_mask asz in
       if op = JRCXZ then
         Next (s with rip := s.rip + n2w len + (if c = 0w then d else 0w))
       else
         let c = c - 1w;
             taken = (c ≠ 0w ∧ (op = LOOP ∨ (op = LOOPE ⇔ s.flags.ZF)))
         in
           Next (write_sized ops asz 1w c s with rip := s.rip + n2w len + (if taken then d else 0w))) ∧
  execute_with ops cpu u (Ret n) len s =
    (let sp = read_reg ops s 4w in
       case load ops 8 sp s of
         NONE => Fault Load
       | SOME v => Next (write_reg ops 4w (sp + 8w + w2w n) s with rip := v)) ∧
  execute_with ops cpu u (Xlat a32 seg) len s =
    (let off = (read_reg ops s 3w + (read_reg ops s 0w && 0xFFw)) && size_mask (addr_reg_size a32) in
     case load ops 1 (segment_base seg s + off) s of
       NONE => Fault Load
     | SOME v => Next (write_sized ops S8 0w v s with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (StringOp op sz rep a32 seg) len s =
    (let asz = addr_reg_size a32; c = read_reg ops s 1w && size_mask asz in
       if rep ≠ NoRep ∧ c = 0w then
         (* With ECX 0, Intel CPUs clear RCX's upper half and truncate RSI
            (MOVS) and RDI (MOVS, STOS) to 32 bits; AMD CPUs leave them. *)
         (if a32 ∧ (read_reg ops s 1w >>> 32 ≠ 0w ∨ op = MOVS ∧ read_reg ops s 6w >>> 32 ≠ 0w ∨
                    (op = MOVS ∨ op = STOS) ∧ read_reg ops s 7w >>> 32 ≠ 0w)
          then Fault Unsupported
          else Next (s with rip := s.rip + n2w len))
       else
         case string_step ops u op sz a32 seg s of
           Fault f => Fault f
         | Next t =>
             if rep = NoRep then Next (t with rip := s.rip + n2w len)
             else
               let c = c - 1w;
                   t = write_sized ops asz 1w c t;
                   stop = (c = 0w ∨ (op = CMPS ∨ op = SCAS) ∧ (rep = RepE ⇔ ¬t.flags.ZF))
               in
                 Next (if stop then t with rip := s.rip + n2w len else t)) ∧
  execute_with ops cpu u Nop len s = Next (s with rip := s.rip + n2w len) ∧
  execute_with ops cpu u (SimdExt ext) len s = execute_simd_ext ops cpu ext len s ∧
  execute_with ops cpu u (ReadSegBase seg wide r) len s =
    Next (write_sized ops (if wide then S64 else S32) r (segment_base (SOME seg) s) s
          with rip := s.rip + n2w len) ∧
  execute_with ops cpu u (WriteSegBase seg wide r) len s =
    (let v = read_reg ops s r && size_mask (if wide then S64 else S32) in
       (* Canonicality for 48-bit linear addresses. *)
       if (v << 16) >> 16 ≠ v then Fault Alignment
       else Next ((if seg = FS then s with fs_base := v else s with gs_base := v)
                  with rip := s.rip + n2w len)) ∧
  execute_with ops cpu u (X87Instr instr) len s =
    execute_x87_mmx ops cpu u instr len s ∧
  execute_with ops cpu u (SseInstr instr) len s =
    execute_sse ops cpu u instr len s ∧
  execute_with ops cpu u (AvxInstr instr) len s =
    execute_avx ops cpu u instr len s ∧
  execute_with ops cpu u (Avx512Instr instr) len s =
    execute_avx512 ops instr len s
End

(* Expand each family dispatch into the same leaf rewrites used for scalar
   instructions. Keep the dispatcher itself available for evaluation. *)
val execute_with_def = save_thm ("execute_with_def",
  let
    val families = map (fn def =>
      let val clauses = map SPEC_ALL (CONJUNCTS def)
      in (fst (strip_comb (lhs (concl (hd clauses)))), clauses) end)
      [execute_x87_mmx_def, execute_sse_def, execute_avx_def, execute_avx512_def]
    fun expand th =
      let val head = fst (strip_comb (rhs (concl th))) in
        case List.find (same_const head o fst) families of
          NONE => [th]
        | SOME (_, clauses) =>
            map (CONV_RULE (LHS_CONV (REWR_CONV (GSYM th)))) clauses
      end
  in
    LIST_CONJ (List.concat (map (expand o SPEC_ALL) (CONJUNCTS execute_with_dispatch_def)))
  end);

Theorem execute_default_cpu:
  execute_with ops default_cpu u i len s = Next t ⇒
  ∀cpu. execute_with ops cpu u i len s = Next t
Proof
  Cases_on `i` >>
  TRY (rename1 `X87Instr x` >> Cases_on `x`) >>
  TRY (rename1 `SseInstr x` >> Cases_on `x`) >>
  TRY (rename1 `AvxInstr x` >> Cases_on `x`) >>
  TRY (rename1 `Avx512Instr x` >> Cases_on `x`) >>
  REWRITE_TAC[execute_with_def]
  >~ [`default_cpu.shld16_over`]
  >- (simp[default_cpu_def, AllCaseEqs()] >> metis_tac[])
  >~ [`default_cpu.bswap16`]
  >- simp[default_cpu_def, AllCaseEqs()]
  >~ [`default_cpu.pause_rexb`]
  >- simp[default_cpu_def]
  >~ [`default_cpu.bit_scan_zero`]
  >- (simp[default_cpu_def, AllCaseEqs()] >> metis_tac[])
  >~ [`vfp_approx_layout fmt`]
  >- (rename1 `vfp_approx_layout fmt` >> Cases_on `fmt` >>
      simp[vfp_approx_layout_def, AllCaseEqs()])
  >~ [`fp_approx_result default_cpu`]
  >- simp[AllCaseEqs()]
  >~ [`execute_simd_ext ops default_cpu ext`]
  >- (Cases_on `ext` >> simp[execute_simd_ext_def] >>
      rename1 `read_sha_xmm ops default_cpu op s len src` >>
      Cases_on `src` >>
      simp[read_sha_xmm_def, default_cpu_def, AllCaseEqs()] >> metis_tac[])
  >~ [`x87_trans_execute ops default_cpu`]
  >- (simp[x87_record_result_next] >> metis_tac[x87_trans_execute_default_cpu])
  >~ [`x87_bcd_load default_cpu`]
  >- (simp[x87_bcd_load_def, default_cpu_def, AllCaseEqs(), LET_THM] >> metis_tac[])
  >~ [`default_cpu.fprem_partial`]
  >- (simp[default_cpu_def, AllCaseEqs(), LET_THM] >> metis_tac[])
  >~ [`x87_save_env_mem ops default_cpu`]
  >- simp[x87_save_env_mem_def, LET_THM, AllCaseEqs()]
  >~ [`fxsave_mem ops default_cpu`]
  >- simp[fxsave_mem_def, LET_THM, AllCaseEqs()] >>
  simp[]
QED

(* The number of consecutive executable bytes from a, at most n. *)
Definition fetchable_def:
  fetchable ops 0 s a = 0n ∧
  fetchable ops (SUC n) s a =
    if allowed Execute (ops.get_perm s.perms a) then SUC (fetchable ops n s (a + 1w)) else 0
End

(* One instruction. u gives the values of flags the instruction leaves
   architecturally undefined. Only the executable bytes of the 15-byte fetch
   window reach the decoder, so bytes the CPU may not fetch never decide the
   outcome: an instruction whose decoding needs a byte past a
   non-executable one is a fetch fault. *)
Definition step_with_def:
  step_with ops cpu u s =
    let n = fetchable ops 15 s s.rip in
      if n = 0 then Fault Fetch
      else case decode (read_bytes ops n s s.rip) of
        Decoded i len => execute_with ops cpu u i len s
      | Truncated => if n < 15 then Fault Fetch else Fault Unsupported
      | Rejected => Fault Unsupported
End

Definition step_def:
  step cpu u (s:x86_state) : x86_state x86_result =
    step_with functional_storage cpu u s
End

Theorem step_default_cpu:
  step default_cpu u s = Next t ⇒ ∀cpu. step cpu u s = Next t
Proof
  simp[step_def, step_with_def, LET_THM] >>
  qabbrev_tac `n = fetchable functional_storage 15 s s.rip` >>
  Cases_on `n = 0` >> simp[] >>
  Cases_on `decode (read_bytes functional_storage n s s.rip)` >> simp[] >>
  strip_tac >> irule execute_default_cpu >> first_assum ACCEPT_TAC
QED

Theorem bit_scan_zero_keep_s32:
  (∀d. cpu.bit_scan_zero F S32 d = SOME d) ∧
  read_operand functional_storage S32 s len src = SOME 0w ∧
  execute_with functional_storage cpu u (BitScan F S32 r src) len s = Next t ⇒
  read_reg functional_storage t r = read_reg functional_storage s r
Proof
  rw[execute_with_def] >> gvs[] >>
  first_x_assum (qspec_then `read_reg functional_storage s r` mp_tac) >>
  simp[read_reg_def, write_reg_def, functional_storage_def]
QED

(* The CPU is fixed across the run. Step k takes its undefined flags from
   u k, so a property over all u covers every choice of flags. *)
Definition x86_next_def:
  x86_next cpu (u:num -> eflags) (k, s) (k', s') ⇔
    k' = k + 1 ∧ step cpu (u k) s = Next s'
End

Definition run_def:
  run cpu (u:num -> eflags) k 0 s = Next s ∧
  run cpu u k (SUC n) s =
    case step cpu (u k) s of
      Next t => run cpu u (k + 1) n t
    | Fault f => Fault f
End

Theorem load_byte:
  load ops 1 a s =
    if allowed Read (ops.get_perm s.perms a) then SOME (w2w (ops.get_byte s.mem a)) else NONE
Proof
  REWRITE_TAC [arithmeticTheory.ONE, load_def, access_ok_def, read_bytes_def, le_word_def] >>
  simp[]
QED

(* Stores *)

Theorem write_bytes_fields:
  ∀bs a s. (write_bytes ops bs a s).regs = s.regs ∧
           (write_bytes ops bs a s).xmm = s.xmm ∧
           (write_bytes ops bs a s).rip = s.rip ∧
           (write_bytes ops bs a s).flags = s.flags ∧
           (write_bytes ops bs a s).perms = s.perms
Proof
  Induct >> simp[write_bytes_def]
QED

Theorem write_bytes_x87[simp]:
  ∀bs a s. (write_bytes ops bs a s).x87 = s.x87
Proof
  Induct >> simp[write_bytes_def]
QED

Theorem write_bytes_vector_upper:
  ∀bs a s. (write_bytes ops bs a s).ymmh = s.ymmh ∧
           (write_bytes ops bs a s).zmmh = s.zmmh ∧
           (write_bytes ops bs a s).zmm16 = s.zmm16 ∧
           (write_bytes ops bs a s).opmask = s.opmask
Proof
  Induct >> simp[write_bytes_def]
QED

Theorem fxsave_fxrstor_preserve_vector_upper:
  (fxsave_mem ops cpu wide a len s = Next t ⇒
     t.ymmh = s.ymmh ∧ t.zmmh = s.zmmh ∧ t.zmm16 = s.zmm16 ∧ t.opmask = s.opmask) ∧
  (fxrstor_mem ops wide a len s = Next t ⇒
     t.ymmh = s.ymmh ∧ t.zmmh = s.zmmh ∧ t.zmm16 = s.zmm16 ∧ t.opmask = s.opmask)
Proof
  simp[fxsave_mem_def, fxrstor_mem_def, LET_THM, AllCaseEqs()] >>
  rw[] >> simp[write_bytes_vector_upper]
QED

Theorem word_offset_suc:
  (a:word64) + n2w (SUC i) = a + 1w + n2w i
Proof
  REWRITE_TAC [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  `1 + i = SUC i` by decide_tac >> simp[]
QED

Theorem write_bytes_unchanged:
  ∀bs a s x. (∀i. i < LENGTH bs ⇒ x ≠ a + n2w i) ⇒
    (write_bytes functional_storage bs a s).mem x = s.mem x
Proof
  Induct >> rw[write_bytes_def] >>
  first_x_assum (qspecl_then [`a + 1w`, `s with mem := functional_storage.put_byte a h s.mem`,
                              `x`] mp_tac) >>
  impl_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `SUC i` mp_tac) >>
      `a + 1w + n2w i = a + n2w (SUC i)` suffices_by simp[] >>
      REWRITE_TAC [word_offset_suc]) >>
  first_x_assum (qspec_then `0` mp_tac) >>
  simp[functional_storage_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem le_bytes_length[simp]:
  ∀n w. LENGTH (le_bytes n w) = n
Proof
  Induct >> simp[le_bytes_def]
QED

(* A store faults, writing nothing (it carries no state), exactly when a
   byte it would write is not readable, not writable or executable. *)
Theorem store_fault:
  store ops n a v s = Fault k ⇔ k = Store ∧ ¬access_ok ops Write n s a
Proof
  Cases_on `k` >> rw[store_def]
QED

(* A store that succeeds had every byte writable, and changes only the
   n stored bytes. *)
Theorem store_footprint:
  store functional_storage n a v s = Next t ⇒
    access_ok functional_storage Write n s a ∧
    t.regs = s.regs ∧ t.xmm = s.xmm ∧ t.rip = s.rip ∧ t.flags = s.flags ∧ t.perms = s.perms ∧
    ∀x. (∀i. i < n ⇒ x ≠ a + n2w i) ⇒ t.mem x = s.mem x
Proof
  rw[store_def] >> simp[write_bytes_fields] >>
  irule write_bytes_unchanged >> simp[]
QED

Theorem store128_fault:
  store128 ops a v s = Fault k ⇔ k = Store ∧ ¬access_ok ops Write 16 s a
Proof
  Cases_on `k` >> rw[store128_def]
QED

(* A 16-byte store that succeeds had every byte writable, and changes only
   the 16 stored bytes. *)
Theorem store128_footprint:
  store128 functional_storage a v s = Next t ⇒
    access_ok functional_storage Write 16 s a ∧
    t.regs = s.regs ∧ t.xmm = s.xmm ∧ t.rip = s.rip ∧ t.flags = s.flags ∧ t.perms = s.perms ∧
    ∀x. (∀i. i < 16 ⇒ x ≠ a + n2w i) ⇒ t.mem x = s.mem x
Proof
  rw[store128_def] >> simp[write_bytes_fields] >>
  irule write_bytes_unchanged >> simp[]
QED
