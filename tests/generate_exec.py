#!/usr/bin/env python3
"""Run the execution cases of cases.py on an x86-64 CPU or under unicorn and
write the observed outcomes to x86ExecCasesScript.sml.

--backend native compiles native_harness.c with cc and runs the cases on the
host (x86-64 Linux only). --backend unicorn runs them under unicorn (QEMU's
TCG engine; `pip install unicorn==2.1.4`) on any host. Both must give the
same file; CI checks the committed one against native hardware. Flags are
recorded only where the architecture defines them. Where a case stops, at
an int3 or a fault, its data window and the watched bytes at the top of the
stack page are recorded too. --fp records MXCSR and --avx records the YMM
upper halves and segment bases. --avx-fp records both MXCSR and the
extended vector state. These suites use the native backend.
"""
import argparse
from dataclasses import dataclass, replace
from pathlib import Path
import struct
import subprocess
import tempfile

from cases import (CODE_BASE, DATA_BASE, DATA_SIZE, ENTRY, M32, MXCSR_RESET, OUTCOME_MASK, RSP,
                   STACK_BASE, STACK_TOP, STACK_WINDOW, AvxFeature, AvxState, ExecCase, exec_cases)
from avx_cases import avx_cases
from avx_fp_cases import avx_fp_cases
from fp_cases import fp_cases

PAGE = 4096
TIMEOUT = 60  # seconds for all native cases; each takes microseconds
PROT_BITS = {"r": 1, "w": 2, "x": 4}  # PROT_READ, PROT_WRITE, PROT_EXEC
FAULTS = {"fetch": "Fetch", "load": "Load", "store": "Store", "divide": "Divide",
          "alignment": "Alignment", "unsupported": "Unsupported", "simd": "Unsupported"}


@dataclass
class Outcome:
    fault: str | None  # a key of FAULTS
    data: bytes  # the DATA_SIZE bytes at DATA_BASE
    stack: bytes  # the STACK_WINDOW bytes at the top of the stack page
    rip: int = 0
    regs: tuple[int, ...] = ()
    xmm: tuple[int, ...] = ()
    flags: int = 0
    mxcsr: int = MXCSR_RESET
    avx: AvxState | None = None


# The VEX 0F38 forms whose SDM result the unicorn backend records, by
# opcode and VEX.pp.
BMI_FIXED = {(0xF5, 0): "bzhi", (0xF5, 3): "pdep", (0xF7, 0): "bextr"}


@dataclass
class BmiFix:
    """A BZHI, PDEP or BEXTR whose SDM result the unicorn backend records:
    its destination register, operand bits, VEX.vvvv register value, and
    ModRM.rm value (None until a memory operand is read)."""
    op: str
    dest: int
    bits: int
    vvvv: int
    rm: int | None

    def result(self) -> tuple[int, bool | None]:
        """The destination value the SDM gives, and CF, or None for PDEP,
        which leaves the flags alone."""
        m = (1 << self.bits) - 1
        src = (self.rm or 0) & m
        if self.op == "pdep":
            value, k = 0, 0
            for i in range(self.bits):
                if src >> i & 1:
                    value |= (self.vvvv >> k & 1) << i
                    k += 1
            return value, None
        if self.op == "bzhi":
            n = self.vvvv & 0xFF
            return (src & ((1 << n) - 1) if n < self.bits else src), n >= self.bits
        start, length = self.vvvv & 0xFF, self.vvvv >> 8 & 0xFF
        return src >> start & ((1 << length) - 1), False


def prot(permissions: str) -> int:
    return sum(PROT_BITS[c] for c in permissions)


def pages(case: ExecCase) -> tuple[bytes, bytes, bytes]:
    code = bytearray(b"\xcc" * PAGE)
    start = ENTRY - CODE_BASE
    code[start:start + len(case.code)] = case.code
    data = bytearray(PAGE)
    data[:len(case.data)] = case.data
    stack = bytearray(PAGE)
    stack[STACK_TOP - STACK_BASE:STACK_TOP - STACK_BASE + 8] = case.ret_addr.to_bytes(8, "little")
    return bytes(code), bytes(data), bytes(stack)


def run_native(cases: list[ExecCase], cc: str) -> list[Outcome]:
    harness = Path(__file__).resolve().parent / "native_harness.c"
    with tempfile.TemporaryDirectory(prefix="x86-native-") as temporary:
        binary = Path(temporary) / "native_harness"
        subprocess.run([cc, "-O1", "-fstack-protector-strong", "-o", str(binary), str(harness)], check=True)
        payload = bytearray()
        for case in cases:
            code, data, stack = pages(case)
            payload += code + data + stack
            payload += struct.pack("<16Q", *case.regs)
            payload += struct.pack("<QQII", case.flags, case.entry, prot(case.data_prot),
                                   prot(case.stack_prot))
            payload += b"".join(x.to_bytes(16, "little") for x in case.xmm)
            features = case.avx_features | AvxFeature.AVX if case.avx else 0
            avx = case.avx or AvxState()
            payload += struct.pack("<II", case.mxcsr, features)
            payload += b"".join(x.to_bytes(16, "little") for x in avx.ymmh)
            payload += struct.pack("<QQ", avx.fs_base, avx.gs_base)
        try:
            output = subprocess.run([str(binary)], input=bytes(payload), stdout=subprocess.PIPE,
                                    check=True, timeout=TIMEOUT).stdout.decode()
        except subprocess.TimeoutExpired as error:
            stalled = cases[(error.stdout or b"").decode().count("\n")]
            raise SystemExit(f"{stalled.name}: no int3 or fault within {TIMEOUT} s") from None
    outcomes = []
    for line in output.splitlines():
        words = line.split()
        data, stack = bytes.fromhex(words[-2]), bytes.fromhex(words[-1])
        mxcsr = int(words[-3], 16)
        if words[0] == "fault":
            outcomes.append(Outcome(words[1], data, stack, mxcsr=mxcsr))
        else:
            values = [int(w, 16) for w in words[1:-3]]
            avx = AvxState(tuple(values[34:50]), values[50], values[51]) if len(values) > 34 else None
            outcomes.append(Outcome(None, data, stack, values[0], tuple(values[1:17]),
                                    tuple(values[18:34]), values[17], mxcsr, avx))
    if len(outcomes) != len(cases):
        raise SystemExit(f"harness reported {len(outcomes)} outcomes for {len(cases)} cases")
    return outcomes


@dataclass(frozen=True)
class MaskedPageProbe:
    case: ExecCase
    access: str
    protected_lane_enabled: bool
    stack_word: int

    def check(self, outcome: Outcome) -> None:
        print(f"{self.case.name}: {outcome.fault or 'completed'}")
        if outcome.fault == self.access:
            return
        if outcome.fault or self.protected_lane_enabled:
            raise SystemExit(f"{self.case.name}: expected a {self.access} fault")
        if int.from_bytes(outcome.stack[-8:], "little") != self.stack_word:
            raise SystemExit(f"{self.case.name}: unexpected stack word")
        if self.case.expected_xmm is not None:
            _, expected = self.case.expected_xmm
            if outcome.xmm[0] != expected or outcome.avx is None or outcome.avx.ymmh[0] != 0:
                raise SystemExit(f"{self.case.name}: unexpected destination vector")


def masked_page_probes() -> list[MaskedPageProbe]:
    regs = [0] * 16
    regs[RSP] = STACK_TOP
    initial = 0x1122334455667788
    source = 0x99aabbccddeeff00
    state = AvxState((1,) + (0,) * 15)
    probes = []
    for name, load, store, vex, bits, features in (
        ("vmaskmovps", 0x2c, 0x2e, 0x71, 32, AvxFeature.AVX),
        ("vmaskmovpd", 0x2d, 0x2f, 0x71, 64, AvxFeature.AVX),
        ("vpmaskmovd", 0x8c, 0x8e, 0x71, 32, AvxFeature.AVX2),
        ("vpmaskmovq", 0x8c, 0x8e, 0xf1, 64, AvxFeature.AVX2),
    ):
        lane_mask = (1 << bits) - 1
        for enabled in (False, True):
            mask = (1 << (bits - 1)) | (int(enabled) << (64 + bits - 1))
            label = "enabled" if enabled else "disabled"
            for access, opcode in (("load", load), ("store", store)):
                # The last eight accessible bytes are at [rsp].
                case = ExecCase(f"{name} {access}, protected lane {label}",
                                bytes((0xc4, 0xe2, vex, opcode, 0x04, 0x24)), regs, 0,
                                ret_addr=initial, xmm=[source, mask] + [0] * 14,
                                expected_xmm=(0, initial & lane_mask) if access == "load" else None,
                                avx=state, avx_features=features)
                expected = initial if access == "load" else (
                    (initial & ~lane_mask) | (source & lane_mask))
                probes.append(MaskedPageProbe(case, access, enabled, expected))
    return probes


def capture_native(cases: list[ExecCase], cc: str, *, avx: bool) -> list[Outcome]:
    if not avx:
        return run_native(cases, cc)
    probes = masked_page_probes()
    captured = run_native(cases + [probe.case for probe in probes], cc)
    for probe, outcome in zip(probes, captured[len(cases):], strict=True):
        probe.check(outcome)
    return captured[:len(cases)]


# The legacy SSE forms whose 16-byte memory operand must be 16-byte
# aligned (#GP otherwise), by opcode after 0F and mandatory prefix: none,
# F2, F3, or 66 (with the 0F 38 and 0F 3A maps). The PS and PD forms are
# alike with and without 66.
ALIGNED_PS_PD = {0x14, 0x15, 0x28, 0x29, 0x2B, *range(0x54, 0x58), 0xC6}
ALIGNED_0F = ALIGNED_PS_PD
ALIGNED_F2_0F = {0x70}
ALIGNED_F3_0F = {0x12, 0x16, 0x70}
ALIGNED_66_0F = ({*range(0x60, 0x6E), 0x6F, 0x70, 0x74, 0x75, 0x76, 0x7F, *range(0xD1, 0xD6),
                  *range(0xD8, 0xE6), *range(0xE7, 0xF0), *range(0xF1, 0xF7), *range(0xF8, 0xFF)}
                 | ALIGNED_PS_PD)
# In the 0F 38 map, all but PMOVSX/PMOVZX (a 32- or 64-bit operand)
# and the F0..FF integer forms; in 0F 3A, the full-width forms
# (PCMPxSTRx's operand needs no alignment).
ALIGNED_66_0F3A = {0x08, 0x09, 0x0C, 0x0D, 0x0E, 0x0F, 0x40, 0x41, 0x42, 0x44, 0xDF}


def aligned_m128(code: bytes) -> bool:
    """Whether the instruction at the start of code has a memory operand
    that must be 16-byte aligned (if it has one)."""
    n = 0
    while code[n] in (0x66, 0x67, 0xF2, 0xF3, 0x2E, 0x3E, 0x26, 0x36) or 0x40 <= code[n] <= 0x4F:
        n += 1
    prefixes, op = set(code[:n]), code[n + 1:n + 3]
    if code[n] != 0x0F or len(op) < 2:
        return False
    if 0xF2 in prefixes or 0xF3 in prefixes:  # F2 or F3 wins over 66
        return op[0] in (ALIGNED_F3_0F if 0xF3 in prefixes else ALIGNED_F2_0F)
    if 0x66 not in prefixes:
        return op[0] in ALIGNED_0F
    return (op[0] in ALIGNED_66_0F
            or op[0] == 0x38 and op[1] < 0xF0 and op[1] & 0xEF not in range(0x20, 0x26)
            or op[0] == 0x3A and op[1] in ALIGNED_66_0F3A)


def run_unicorn(cases: list[ExecCase]) -> list[Outcome]:
    import unicorn
    from unicorn import x86_const as x86

    order = [x86.UC_X86_REG_RAX, x86.UC_X86_REG_RCX, x86.UC_X86_REG_RDX, x86.UC_X86_REG_RBX,
             x86.UC_X86_REG_RSP, x86.UC_X86_REG_RBP, x86.UC_X86_REG_RSI, x86.UC_X86_REG_RDI,
             x86.UC_X86_REG_R8, x86.UC_X86_REG_R9, x86.UC_X86_REG_R10, x86.UC_X86_REG_R11,
             x86.UC_X86_REG_R12, x86.UC_X86_REG_R13, x86.UC_X86_REG_R14, x86.UC_X86_REG_R15]
    xmm = [getattr(x86, f"UC_X86_REG_XMM{i}") for i in range(16)]
    bits = {"r": unicorn.UC_PROT_READ, "w": unicorn.UC_PROT_WRITE, "x": unicorn.UC_PROT_EXEC}
    outcomes = []
    for case in cases:
        # A fresh engine per case: unicorn keeps translated blocks across runs.
        uc = unicorn.Uc(unicorn.UC_ARCH_X86, unicorn.UC_MODE_64)
        # The default QEMU64 model does not expose ADX.
        uc.ctl_set_cpu_model(x86.UC_CPU_X86_BROADWELL)
        code, data, stack = pages(case)
        for base, content, prot in [
                (CODE_BASE, code, unicorn.UC_PROT_READ | unicorn.UC_PROT_EXEC),
                (DATA_BASE, data, sum(bits[c] for c in case.data_prot)),
                (STACK_BASE, stack, sum(bits[c] for c in case.stack_prot))]:
            uc.mem_map(base, PAGE, prot)
            uc.mem_write(base, content)
        for reg, value in zip(order, case.regs):
            uc.reg_write(reg, value)
        for reg, value in zip(xmm, case.xmm):
            uc.reg_write(reg, value)
        uc.reg_write(x86.UC_X86_REG_EFLAGS, 0x202 | case.flags)
        trapped = []
        uc.hook_add(unicorn.UC_HOOK_INTR, lambda uc, number, _: (trapped.append(number), uc.emu_stop()))

        def windows() -> tuple[bytes, bytes]:
            return (bytes(uc.mem_read(DATA_BASE, DATA_SIZE)),
                    bytes(uc.mem_read(STACK_BASE + PAGE - STACK_WINDOW, STACK_WINDOW)))

        # Unicorn writes the bytes of a page-crossing store that fall in a
        # writable page before faulting on the rest, and splits a 16-byte
        # store into two 8-byte writes; hardware writes none. So the windows
        # of a store fault are those before the faulting instruction.
        writable = [base for base, permissions in [(DATA_BASE, case.data_prot),
                                                   (STACK_BASE, case.stack_prot)]
                    if "w" in permissions]
        before_instruction: list[tuple[bytes, bytes]] = []
        before_store_fault: list[tuple[bytes, bytes]] = []

        def on_write(uc, access, address, size, value, _) -> None:
            if aligned_access[0] and address % 16:
                misaligned.append(address)
                uc.emu_stop()
            aligned_access[0] = False
            if not all((a & ~(PAGE - 1)) in writable for a in (address, address + size - 1)):
                before_store_fault.append(before_instruction[-1])

        # Unicorn omits the #GP of misaligned legacy SIMD accesses. Stop at
        # the first access, and record the windows from before the
        # instruction, as hardware faults before any access.
        aligned_access = [False]
        misaligned = []

        # Unicorn's QEMU 5 core gets BZHI and BEXTR wrong at an index or
        # length at or past the operand size: at BZHI index 63 it sets CF,
        # and past the top bit it clears that bit, where the SDM sets CF only
        # past the top bit and keeps the source there; it caps BEXTR's length
        # below the operand size. Its 32-bit BEXTR shifts in the source
        # register's upper half, and its 32-bit PDEP leaves the upper half
        # set. It also gets BLSI's CF wrong, which the SDM sets on a nonzero
        # source, that is a nonzero result. So the backend records the SDM's
        # result of every BZHI, BEXTR (with ZF, SF, CF and OF) and PDEP, and
        # BLSI's CF from its destination register (VEX.vvvv).
        # Flags written from a hook don't survive QEMU's lazy flag state, so
        # these corrections go into the outcome, and such an instruction must
        # be the case's last.
        bmi: list[BmiFix] = []
        fix_blsi: list[int] = []
        # It also adds PHADDD's source pairs after writing the destination's,
        # so with one register for both, the upper two lanes come out wrong;
        # the backend writes the SDM's result instead.
        fix_xmm: list[tuple[int, int]] = []
        # When a 32-bit CMPXCHG with a register destination fails, it writes
        # the destination back, clearing its upper half, where hardware leaves
        # the register alone; the backend restores it.
        # It likewise zero-extends the destination of a zero-source 32-bit
        # BSF/BSR, while the de-facto profile keeps the full old destination.
        fix_reg: list[tuple[int, int]] = []

        def on_instruction(uc, address, size, _) -> None:
            if (bmi or fix_blsi) and uc.mem_read(address, 1) != b"\xcc":
                raise SystemExit(f"{case.name}: BZHI, PDEP, BEXTR or BLSI before another instruction")
            if fix_xmm:
                reg, value = fix_xmm.pop()
                uc.reg_write(xmm[reg], value)
            while fix_reg:
                reg, value = fix_reg.pop()
                uc.reg_write(order[reg], value)
            before_instruction[:] = [windows()]
            b = bytes(uc.mem_read(address, size))
            if size >= 5 and b[0] == 0xC4 and b[1] & 0x1F == 2 and b[2] & 0x03 == 0 \
                    and b[3] == 0xF3 and b[4] >> 3 & 7 == 3:
                fix_blsi.append(~b[2] >> 3 & 15)
            if size >= 5 and b[0] == 0xC4 and b[1] & 0x1F == 2 and b[2] & 0x04 == 0 \
                    and (b[3], b[2] & 3) in BMI_FIXED:
                rm = uc.reg_read(order[(b[4] & 7) | (~b[1] >> 2 & 8)]) if b[4] >> 6 == 3 else None
                bmi.append(BmiFix(BMI_FIXED[b[3], b[2] & 3], (b[4] >> 3 & 7) | (~b[1] >> 4 & 8),
                                  64 if b[2] & 0x80 else 32,
                                  uc.reg_read(order[~b[2] >> 3 & 15]), rm))
            rex = b[0] if 0x40 <= b[0] <= 0x4F else 0
            op = b[1:] if rex else b
            if op[:2] == b"\x0f\xb1" and len(op) == 3 and op[2] >> 6 == 3 and not rex & 8:
                dest = (op[2] & 7) | (rex & 1) << 3
                value = uc.reg_read(order[dest])
                if uc.reg_read(order[0]) & M32 != value & M32:
                    fix_reg.append((dest, value))
            if op[:2] in (b"\x0f\xbc", b"\x0f\xbd") and len(op) == 3 \
                    and op[2] >> 6 == 3 and not rex & 8:
                dest = (op[2] >> 3 & 7) | (rex & 4) << 1
                source = (op[2] & 7) | (rex & 1) << 3
                value = uc.reg_read(order[source])
                if value & M32 == 0:
                    fix_reg.append((dest, uc.reg_read(order[dest])))
            rest = b[2:] if len(b) > 1 and 0x40 <= b[1] <= 0x4F else b[1:]
            if b[:1] == b"\x66" and rest[:3] == b"\x0f\x38\x02" and len(rest) == 4 \
                    and rest[3] >> 6 == 3:
                rex = b[1] if len(b) == 6 else 0
                reg = (rest[3] >> 3 & 7) | (rex & 4) << 1
                if reg == (rest[3] & 7) | (rex & 1) << 3:
                    v = uc.reg_read(xmm[reg])
                    sums = [(v >> 64 * i & M32) + (v >> 64 * i + 32 & M32) & M32 for i in (0, 1)]
                    fix_xmm.append((reg, sum(x << 32 * i for i, x in enumerate(sums * 2))))
            # PCMPESTRI and PCMPESTRM take the lengths from EAX and EDX even
            # with REX.W, and the absolute value of -2^31 as negative, where the
            # SDM saturates |EAX| and |EDX| (RAX and RDX with REX.W) to 16 bytes
            # or 8 words. The backend runs them on the saturated lengths and
            # restores RAX and RDX at the next instruction.
            if b[:1] == b"\x66" and rest[:3] in (b"\x0f\x3a\x60", b"\x0f\x3a\x61"):
                bits = 64 if len(b) > 1 and b[1] & 0xF8 == 0x48 else 32
                for reg in (0, 2):
                    value = uc.reg_read(order[reg])
                    signed = value & (1 << bits) - 1
                    signed -= signed >> bits - 1 << bits
                    fix_reg.append((reg, value))
                    uc.reg_write(order[reg], min(abs(signed), 8 if b[-1] & 1 else 16))
            aligned_access[0] = aligned_m128(b)

        def on_read(uc, access, address, size, value, _) -> bool:
            """Record a BZHI, PDEP or BEXTR memory operand; check the address on the
            first half of the 16-byte read."""
            if access == unicorn.UC_MEM_READ and bmi and bmi[-1].rm is None:
                bmi[-1].rm = int.from_bytes(uc.mem_read(address, size), "little")
            if aligned_access[0] and address % 16:
                misaligned.append(address)
                uc.emu_stop()
            aligned_access[0] = False
            return False

        uc.hook_add(unicorn.UC_HOOK_CODE, on_instruction)
        uc.hook_add(unicorn.UC_HOOK_MEM_WRITE, on_write)
        uc.hook_add(unicorn.UC_HOOK_MEM_READ, on_read)
        uc.hook_add(unicorn.UC_HOOK_MEM_READ_INVALID, on_read)
        fault = None
        try:
            uc.emu_start(case.entry, -1, count=100000)
        except unicorn.UcError as error:
            kinds = {unicorn.UC_ERR_FETCH_PROT: "fetch", unicorn.UC_ERR_FETCH_UNMAPPED: "fetch",
                     unicorn.UC_ERR_READ_PROT: "load", unicorn.UC_ERR_READ_UNMAPPED: "load",
                     unicorn.UC_ERR_WRITE_PROT: "store", unicorn.UC_ERR_WRITE_UNMAPPED: "store",
                     unicorn.UC_ERR_INSN_INVALID: "unsupported"}
            if error.errno not in kinds:
                raise SystemExit(f"{case.name}: unexpected unicorn error {error}")
            fault = kinds[error.errno]
        fault_traps = {0: "divide", 6: "unsupported", 13: "alignment"}
        if len(trapped) == 1 and trapped[0] in fault_traps:
            fault = fault_traps[trapped[0]]
        if misaligned:
            fault = "alignment"
        if fault:
            outcomes.append(Outcome(fault, *(before_store_fault[0] if fault == "store"
                                             else before_instruction[-1] if misaligned
                                             else windows())))
            continue
        if trapped != [3]:
            raise SystemExit(f"{case.name}: stopped without reaching int3 ({trapped})")
        regs = [uc.reg_read(r) for r in order]
        flags = uc.reg_read(x86.UC_X86_REG_EFLAGS) & OUTCOME_MASK
        for f in bmi:
            value, cf = f.result()
            regs[f.dest] = value
            if cf is not None:
                flags = flags & ~0x8C1 | cf | (value == 0) << 6 | (value >> f.bits - 1 & 1) << 7
        for dest in fix_blsi:
            flags = flags & ~1 | (regs[dest] != 0)
        outcomes.append(Outcome(None, *windows(), uc.reg_read(x86.UC_X86_REG_RIP) - 1,
                                tuple(regs), tuple(uc.reg_read(r) for r in xmm), flags))
    return outcomes


def words(values, width: int = 0) -> str:
    return "[" + "; ".join(f"0x{v:0{width}x}w" for v in values) + "]"


def perm(permissions: str) -> str:
    return "perm " + " ".join("T" if c in permissions else "F" for c in "rwx")


def render(cases: list[ExecCase], outcomes: list[Outcome]) -> str:
    lines = ["(* Generated by generate_exec.py from cases.py. *)", "Theory x86ExecCases",
             "Ancestors x86Isa", "",
             "(* entry, RAX..R15, XMM0..XMM15, flags, data window at DATA_BASE, return",
             "   address at STACK_TOP, data page permissions, stack page permissions *)",
             "Type exec_input = ``:word64 # word64 list # word128 list # word64 # word8 list #",
             "                     word64 # perm # perm``",
             "",
             "(* The int3 reached, with RAX..R15, XMM0..XMM15 and the flags there (CF PF",
             "   AF ZF SF DF OF bits, those outside the mask cleared), and the mask of flags",
             "   compared: all but the undefined ones. Or the fault raised. *)",
             "Datatype:",
             "  outcome = Reached word64 (word64 list) (word128 list) word64 word64",
             "          | Faulted fault_kind",
             "End", "",
             "(* Bytes at ENTRY in a code page of int3s, inputs, observed outcome, and the",
             "   bytes observed where the case stopped in the data window and at the top",
             "   of the stack page. *)",
             "Type exec_case = ``:word8 list # exec_input # outcome # word8 list # word8 list``",
             ""]
    for number, (case, outcome) in enumerate(zip(cases, outcomes, strict=True)):
        lines += [f"(* {case.name} *)", f"Definition exec_case_{number}_def:",
                  f"  exec_case_{number} : exec_case =", *render_case(case, outcome),
                  "End", ""]
    lines += ["Definition exec_case_count_def:", f"  exec_case_count = {len(cases)}n", "End", ""]
    return "\n".join(lines)


def render_case(case: ExecCase, outcome: Outcome) -> list[str]:
    if outcome.fault:
        result = "Faulted " + FAULTS[outcome.fault]
    else:
        mask = OUTCOME_MASK & ~case.undefined
        result = (f"Reached 0x{outcome.rip:x}w\n       {words(outcome.regs, 16)}\n"
                  f"       {words(outcome.xmm)}\n"
                  f"       0x{outcome.flags & mask:x}w 0x{mask:x}w")
    return [f"    ({words(case.code, 2)},",
            f"     (0x{case.entry:x}w, {words(case.regs, 16)},",
            f"      {words(case.xmm)},",
            f"      0x{case.flags:x}w, {words(case.data, 2)},",
            f"      0x{case.ret_addr:x}w, {perm(case.data_prot)}, {perm(case.stack_prot)}),",
            f"     {result},",
            f"     {words(outcome.data[:len(case.data)], 2)},",
            f"     {words(outcome.stack[STACK_WINDOW - case.stack_watch:], 2)})"]


def render_fp(cases: list[ExecCase], outcomes: list[Outcome]) -> str:
    lines = ["(* Generated by generate_exec.py --fp from fp_cases.py on x86-64. *)",
             "Theory x86FpCases", "Ancestors x86ExecCases", "",
             "Type fp_case = ``:word32 # word32 # exec_case``", ""]
    for number, (case, outcome) in enumerate(zip(cases, outcomes, strict=True)):
        outcome = check_approximation(case, outcome)
        lines += [f"(* {case.name} *)", f"Definition fp_case_{number}_def:",
                  f"  fp_case_{number} : fp_case =",
                  f"    (0x{case.mxcsr:x}w, 0x{outcome.mxcsr:x}w,"]
        lines += [" " + line for row in render_case(case, outcome) for line in row.splitlines()]
        lines[-1] += ")"
        lines += ["End", ""]
    lines += ["Definition fp_case_count_def:", f"  fp_case_count = {len(cases)}n", "End", ""]
    return "\n".join(lines)


def avx_term(avx: AvxState) -> str:
    return f"({words(avx.ymmh)}, 0x{avx.fs_base:x}w, 0x{avx.gs_base:x}w)"


def render_avx(cases: list[ExecCase], outcomes: list[Outcome], *, floating_point: bool = False) -> str:
    lines = ["(* The trial and FS/GS cases are native x86-64 captures. The packed",
             "   integer, vector move, and lane operation cases use model-seeded expectations.",
             "   Replay every case on x86-64 with generate_exec.py --avx --check. *)",
             "Theory x86AvxCases", "Ancestors x86ExecCases", "",
             "Type avx_state = ``:word128 list # word64 # word64``",
             "Type avx_case = ``:avx_state # avx_state option # exec_case``", ""]
    stem = "avx_case"
    if floating_point:
        stem = "avx_fp_case"
        lines = ["(* Inputs in avx_fp_cases.py. Replay on x86-64 with generate_exec.py --avx-fp --check. *)",
                 "Theory x86AvxFpCases", "Ancestors x86AvxCases", "",
                 "Type avx_fp_case = ``:word32 # word32 # avx_case``", ""]
    for number, (case, outcome) in enumerate(zip(cases, outcomes, strict=True)):
        assert case.avx is not None
        if floating_point:
            outcome = check_approximation(case, outcome)
        observed = "NONE" if outcome.avx is None else f"SOME {avx_term(outcome.avx)}"
        lines += [f"(* {case.name} *)", f"Definition {stem}_{number}_def:",
                  f"  {stem}_{number} : {stem} ="]
        if floating_point:
            # Faults carry no post-state in the model.
            mxcsr = case.mxcsr if outcome.fault else outcome.mxcsr
            lines += [f"    (0x{case.mxcsr:x}w, 0x{mxcsr:x}w,"]
        lines += [f"    ({avx_term(case.avx)},", f"     {observed},"]
        lines += [" " + line for row in render_case(case, outcome) for line in row.splitlines()]
        lines[-1] += "))" if floating_point else ")"
        lines += ["End", ""]
    lines += [f"Definition {stem}_count_def:", f"  {stem}_count = {len(cases)}n", "End", ""]
    return "\n".join(lines)


def check_approximation(case: ExecCase, outcome: Outcome) -> Outcome:
    if not case.ymm0_approximations or outcome.fault:
        return outcome
    avx = outcome.avx
    ymm0 = outcome.xmm[0] | ((avx.ymmh[0] << 128) if avx is not None else 0)
    for approximation in case.ymm0_approximations:
        shift = 32 * approximation.lane
        bits = (ymm0 >> shift) & M32
        actual = struct.unpack("<f", bits.to_bytes(4, "little"))[0]
        if not abs(actual - approximation.ideal) <= abs(approximation.ideal) * (1.5 * 2 ** -12):
            raise SystemExit(
                f"{case.name}: YMM0 lane {approximation.lane} result {bits:#010x} exceeds the error bound"
            )
        ymm0 = (ymm0 & ~(M32 << shift)) | (approximation.captured << shift)
    if avx is not None:
        avx = replace(avx, ymmh=(ymm0 >> 128, *avx.ymmh[1:]))
    return replace(outcome, xmm=(ymm0 & ((1 << 128) - 1), *outcome.xmm[1:]), avx=avx)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=["native", "unicorn"], default="native")
    parser.add_argument("--cc", default="cc", help="C compiler for the native harness")
    suites = parser.add_mutually_exclusive_group()
    suites.add_argument("--fp", action="store_true", help="generate native floating-point cases")
    suites.add_argument("--avx", action="store_true", help="generate native AVX cases")
    suites.add_argument("--avx-fp", action="store_true", help="generate native AVX floating-point cases")
    parser.add_argument("--check", action="store_true",
                        help="fail if the committed theory differs instead of writing it")
    args = parser.parse_args()
    if (args.fp or args.avx or args.avx_fp) and args.backend != "native":
        parser.error("--fp, --avx and --avx-fp require the native backend")
    directory = Path(__file__).resolve().parent
    if args.avx_fp:
        cases = avx_fp_cases()
    else:
        cases = avx_cases() if args.avx else fp_cases() if args.fp else exec_cases()
    outcomes = (capture_native(cases, args.cc, avx=args.avx)
                if args.backend == "native" else run_unicorn(cases))
    for case, outcome in zip(cases, outcomes, strict=True):
        if case.expected_fault is not None and outcome.fault != case.expected_fault:
            raise SystemExit(f"{case.name}: expected {case.expected_fault} fault, got {outcome.fault}")
        if case.expected_reg is not None:
            register, value = case.expected_reg
            if outcome.fault is not None or outcome.regs[register] != value:
                raise SystemExit(f"{case.name}: {args.backend} did not produce register {register}={value:#x}")
        if case.expected_xmm is not None:
            register, value = case.expected_xmm
            if outcome.fault is not None or outcome.xmm[register] != value:
                raise SystemExit(f"{case.name}: {args.backend} did not produce XMM{register}={value:032x}")
        if case.expected_data is not None:
            offset, expected = case.expected_data
            if outcome.fault is not None or outcome.data[offset:offset + len(expected)] != expected:
                raise SystemExit(f"{case.name}: {args.backend} did not write {expected.hex()}")
    if args.avx_fp:
        output = directory / "x86AvxFpCasesScript.sml"
        rebuilt = render_avx(cases, outcomes, floating_point=True)
    elif args.avx:
        output = directory / "x86AvxCasesScript.sml"
        rebuilt = render_avx(cases, outcomes)
    elif args.fp:
        output = directory / "x86FpCasesScript.sml"
        rebuilt = render_fp(cases, outcomes)
    else:
        output = directory / "x86ExecCasesScript.sml"
        rebuilt = render(cases, outcomes)
    if args.check:
        if output.read_bytes() != rebuilt.encode():
            committed = output.read_text().splitlines()
            for number, (old, new) in enumerate(zip(committed, rebuilt.splitlines()), 1):
                if old != new:
                    print(f"line {number}:\n  committed: {old}\n  {args.backend}: {new}")
            raise SystemExit(f"{args.backend} outcomes differ from {output.name}")
        print(f"{len(cases)} execution cases in {output.name} match on {args.backend}")
    else:
        output.write_text(rebuilt)


if __name__ == "__main__":
    main()
