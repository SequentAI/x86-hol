#!/usr/bin/env python3
"""Run the execution cases of cases.py on an x86-64 CPU or under unicorn and
write the observed outcomes and the HOL replay scripts.

--backend native compiles native_harness.c with cc and runs the cases on the
host (x86-64 Linux only). --backend unicorn runs them under unicorn (QEMU's
TCG engine; `pip install unicorn==2.1.4`) on any host. Both must give the
same files; CI checks the committed cases against native hardware. Flags are
recorded only where the architecture defines them. Where a case stops, at
an int3 or a fault, its data window and the watched bytes at the top of the
stack page are recorded too. --fp records MXCSR and --avx checks AVX and gathers and records the YMM
upper halves and segment bases. --avx-fp records both MXCSR and the
extended vector state, as do --f16c and --fma. --x87 compares x87
stack state after x87 and MMX instructions. These suites use the native backend.
"""
import argparse
import re
import struct
from collections import Counter
from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace
from pathlib import Path

from avx_cases import avx_cases, gather_cases
from avx_fp_cases import avx_fp_cases
from cases import (
    CODE_BASE,
    DATA_BASE,
    DATA_SIZE,
    M32,
    OUTCOME_MASK,
    RDI,
    RSP,
    STACK_BASE,
    STACK_TOP,
    STACK_WINDOW,
    CpuFeature,
    AvxState,
    ExecCase,
    EvexState,
    X87State,
    exec_cases,
)
from evex_cases import evex_cases
from evex_native import EvexReplay, live_capture, recorded_replays
from f16c_cases import f16c_cases
from fma_cases import fma_cases
from fp_cases import fp_cases
from generated import check_generated
from mmx_cases import mmx_cases
from native_exec import (
    PAGE,
    NativeCapture,
    NativeCpu,
    NativeSetup,
    Outcome,
    Skipped,
    native_binding,
    native_setup,
    pages,
    parse_native_outcome,
    run_native,
)
from stateless_cases import is_sha_alignment_probe, stateless_cases
from x87_cases import x87_cases
from x87_slice5 import Slice5Case, recorded_cases

FAULTS = {"fetch": "Fetch", "load": "Load", "store": "Store", "divide": "Divide",
          "alignment": "Alignment", "unsupported": "Unsupported", "simd": "Unsupported",
          "x87": "Unsupported"}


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
        ("vmaskmovps", 0x2c, 0x2e, 0x71, 32, CpuFeature.AVX),
        ("vmaskmovpd", 0x2d, 0x2f, 0x71, 64, CpuFeature.AVX),
        ("vpmaskmovd", 0x8c, 0x8e, 0x71, 32, CpuFeature.AVX2),
        ("vpmaskmovq", 0x8c, 0x8e, 0xf1, 64, CpuFeature.AVX2),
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
                                avx=state, required_features=features)
                expected = initial if access == "load" else (
                    (initial & ~lane_mask) | (source & lane_mask))
                probes.append(MaskedPageProbe(case, access, enabled, expected))
    mask_regs = regs.copy()
    mask_regs[RDI] = STACK_TOP
    for enabled in (False, True):
        label = "enabled" if enabled else "disabled"
        mask = 0x80 | (int(enabled) << 71)
        case = ExecCase(f"vmaskmovdqu store, protected byte {label}",
                        bytes.fromhex("c5f9f7c1"), mask_regs, 0,
                        ret_addr=initial, xmm=[source, mask] + [0] * 14, avx=state)
        expected = (initial & ~0xFF) | (source & 0xFF)
        probes.append(MaskedPageProbe(case, "store", enabled, expected))
    return probes


def capture_native(cases: list[ExecCase], cc: str, *, avx: bool) -> list[Outcome]:
    if not avx:
        return run_native(cases, cc).require_outcomes(cases)
    probes = masked_page_probes()
    all_cases = cases + [probe.case for probe in probes]
    captured = run_native(all_cases, cc).require_outcomes(all_cases)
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


def words(values: Iterable[int], width: int = 0) -> str:
    return "[" + "; ".join(f"0x{v:0{width}x}w" for v in values) + "]"


def perm(permissions: str) -> str:
    return "perm " + " ".join("T" if c in permissions else "F" for c in "rwx")


def memory_term(data: bytes, *, packed: bool) -> str:
    if packed and len(data) >= 80:
        return f"(bytes_of_num {len(data)} 0x{int.from_bytes(data, 'little'):x})"
    return words(data, 2)



def page_term(data: bytes) -> str:
    if not data:
        return "[]"
    pieces = re.split(b"(\x00{64,})", data)
    terms = [f"(REPLICATE {len(piece)} 0w)" if index % 2 else memory_term(piece, packed=True)
             for index, piece in enumerate(pieces) if piece]
    return "(" + " ++ ".join(terms) + ")"

def render_case(case: ExecCase, outcome: Outcome, *, packed: bool = False,
                whole_pages: bool = False) -> list[str]:
    if outcome.fault:
        result = "Faulted " + FAULTS[outcome.fault]
    else:
        mask = OUTCOME_MASK & ~case.undefined
        result = (f"Reached 0x{outcome.rip:x}w\n       {words(outcome.regs, 16)}\n"
                  f"       {words(outcome.xmm)}\n"
                  f"       0x{outcome.flags & mask:x}w 0x{mask:x}w")
    initial_data = page_term(case.data) if whole_pages else memory_term(case.data, packed=packed)
    data = page_term(outcome.data) if whole_pages else memory_term(outcome.data[:len(case.data)], packed=packed)
    stack = page_term(outcome.stack) if whole_pages else words(
        outcome.stack[STACK_WINDOW - case.stack_watch:], 2)
    return [f"    ({words(case.code, 2)},",
            f"     (0x{case.entry:x}w, {words(case.regs, 16)},",
            f"      {words(case.xmm)},",
            f"      0x{case.flags:x}w, {initial_data},",
            f"      0x{case.ret_addr:x}w, {perm(case.data_prot)}, {perm(case.stack_prot)}),",
            f"     {result},",
            f"     {data},",
            f"     {stack})"]


def render_wrapped_case(case: ExecCase, outcome: Outcome, *header: str,
                        packed: bool = False, whole_pages: bool = False) -> list[str]:
    lines = [*header,
             *(" " + line for row in render_case(case, outcome, packed=packed, whole_pages=whole_pages)
               for line in row.splitlines())]
    lines[-1] += ")"
    return lines


def render_fp(case: ExecCase, outcome: Outcome) -> list[str]:
    outcome = check_approximation(case, outcome)
    return render_wrapped_case(case, outcome, f"    (0x{case.mxcsr:x}w, 0x{outcome.mxcsr:x}w,")


def avx_term(avx: AvxState) -> str:
    return f"({words(avx.ymmh)}, 0x{avx.fs_base:x}w, 0x{avx.gs_base:x}w)"


def render_avx(case: ExecCase, outcome: Outcome) -> list[str]:
    assert case.avx is not None
    observed = "NONE" if outcome.avx is None else f"SOME {avx_term(outcome.avx)}"
    return render_wrapped_case(case, outcome, f"    ({avx_term(case.avx)},", f"     {observed},")


def render_avx_fp(case: ExecCase, outcome: Outcome) -> list[str]:
    outcome = check_approximation(case, outcome)
    # Faults carry no post-state in the model.
    mxcsr = case.mxcsr if outcome.fault else outcome.mxcsr
    lines = [f"    (0x{case.mxcsr:x}w, 0x{mxcsr:x}w,", *render_avx(case, outcome)]
    lines[-1] += ")"
    return lines


def x87_term(x87: X87State, mask: int) -> str:
    return f"({words(x87.st, 20)}, 0x{x87.fcw:04x}w, 0x{x87.fsw & mask:04x}w, 0x{x87.tags:02x}w)"



def evex_term(evex: EvexState, avx: AvxState, mxcsr: int, x87: X87State) -> str:
    return (f"({words(evex.zmm)}, {words(evex.masks)}, "
            f"0x{avx.fs_base:x}w, 0x{avx.gs_base:x}w, 0x{mxcsr:x}w, {x87_term(x87, 0xFFFF)})")


def render_evex(case: ExecCase, outcome: Outcome) -> list[str]:
    assert case.evex is not None and case.avx is not None
    assert outcome.evex is not None and outcome.avx is not None and outcome.x87 is not None
    initial = evex_term(case.evex, case.avx, case.mxcsr, case.x87 or X87State())
    observed = evex_term(outcome.evex, outcome.avx, outcome.mxcsr, outcome.x87)
    fault = "NONE" if outcome.fault is None else f"SOME {FAULTS[outcome.fault]}"
    projected = case.evex_project_fault
    final = replace(outcome, fault=None, data=b"", stack=b"") if projected else replace(outcome, fault=None)
    return render_wrapped_case(case, final, f"    ({initial},", f"     {observed},",
                               f"     {fault}, {'F' if projected else 'T'},", packed=True, whole_pages=True)

def render_x87_state(case: ExecCase, outcome: Outcome, *, compare_fault_state: bool = True,
                     packed: bool = False) -> list[str]:
    assert case.x87 is not None and outcome.x87 is not None
    if case.x87_fault_flag:
        raised = outcome.x87.fsw & ~case.x87.fcw & 0x3F
        if (outcome.fault != "x87" or case.code[-1] != 0x9B
                or outcome.rip != case.entry + len(case.code) - 1 or raised != case.x87_fault_flag):
            raise SystemExit(
                f"{case.name}: expected #MF on FWAIT with flag {case.x87_fault_flag:#x}, "
                f"captured {outcome.fault} at {outcome.rip:#x} with unmasked flags {raised:#x}"
            )
        # The model faults at the arithmetic instruction, before writing its result.
        outcome = replace(outcome, x87=case.x87, rip=case.entry)
    mask = case.x87_status_mask
    observed = x87_term(outcome.x87, mask)
    if outcome.fault and not compare_fault_state:
        # The model stops at an MMX fault without a successor state.
        observed, mask = "([], 0w, 0w, 0w)", 0
        outcome = replace(outcome, data=b"", stack=b"")
    return render_wrapped_case(
        case, outcome,
        f"    ({x87_term(case.x87, 0xFFFF)},",
        f"     {observed}, 0x{mask:04x}w, 0x{outcome.rip:x}w,",
        f"     0x{case.mxcsr:08x}w,",
        packed=packed,
    )


def render_x87(case: ExecCase, outcome: Outcome) -> list[str]:
    if outcome.mxcsr != case.mxcsr:
        raise SystemExit(
            f"{case.name}: expected MXCSR {case.mxcsr:#010x}, captured {outcome.mxcsr:#010x}"
        )
    return render_x87_state(case, outcome)


def render_mmx(case: ExecCase, outcome: Outcome) -> list[str]:
    lines = render_x87_state(case, outcome, compare_fault_state=False)
    mxcsr = 0 if outcome.fault else outcome.mxcsr
    lines[0] = f"    (0x{mxcsr:08x}w, {lines[0].lstrip()}"
    lines[-1] += ")"
    return lines


def render_x87_slice5(fixture: Slice5Case) -> list[str]:
    case = fixture.case
    stop = case.entry
    if case.expected_fault != "alignment":
        stop += len(case.code) - (case.expected_fault == "x87")
    expected = Outcome(case.expected_fault, fixture.data, b"", rip=stop,
                       regs=tuple(case.regs), xmm=fixture.xmm, flags=case.flags,
                       mxcsr=fixture.mxcsr, x87=fixture.expected)
    lines = [f"    ({fixture.cpu_term()}, 0x{fixture.mxcsr:08x}w,",
             *render_x87_state(case, expected, compare_fault_state=False, packed=True)]
    lines[-1] += ")"
    return lines


def check_x87_slice5_native(fixtures: list[Slice5Case], cc: str) -> None:
    cases = [fixture.case for fixture in fixtures]
    captured = run_native(cases, cc).require_outcomes(cases)
    for fixture, actual in zip(fixtures, captured, strict=True):
        case = fixture.case
        actual_x87 = actual.x87
        assert actual_x87 is not None
        if actual.fault != case.expected_fault:
            raise SystemExit(f"{case.name}: expected {case.expected_fault}, observed {actual.fault}")
        if actual.fault == "x87":
            pending = actual_x87.fsw & ~actual_x87.fcw & 0x3F
            if actual.rip != case.entry + len(case.code) - 1 or pending != 4:
                raise SystemExit(f"{case.name}: expected pending #Z at FWAIT, got {pending:#x} at {actual.rip:#x}")
        if actual.fault is not None:
            continue
        mask = case.x87_status_mask
        expected = fixture.expected
        try:
            normalized = fixture.check_arithmetic(actual_x87)
        except ValueError as error:
            raise SystemExit(str(error)) from None
        if replace(normalized, fsw=normalized.fsw & mask) != replace(expected, fsw=expected.fsw & mask):
            raise SystemExit(f"{case.name}: expected {expected}, observed {actual_x87} (FSW mask {mask:#x})")
        if actual.rip != case.entry + len(case.code) or (
            actual.regs != tuple(case.regs) or actual.flags != case.flags
            or actual.xmm != fixture.xmm or actual.mxcsr != fixture.mxcsr
        ):
            raise SystemExit(f"{case.name}: native RIP, integer, XMM or MXCSR state differs")
        actual_data = fixture.masked_data(actual.data)
        if actual_data != fixture.data:
            offset = next(i for i, (got, want) in enumerate(zip(actual_data, fixture.data, strict=True)) if got != want)
            raise SystemExit(f"{case.name}: image byte {offset:#x} is {actual_data[offset]:#04x}, "
                             f"expected {fixture.data[offset]:#04x}")


def sync_x87_slice5(directory: Path, *, check: bool, cc: str | None = None) -> None:
    profiles = recorded_cases()
    if cc is not None:
        cpu_info = Path("/proc/cpuinfo").read_text()
        for vendor, fixtures in profiles:
            if re.search(rf"^vendor_id\s*:\s*{vendor}$", cpu_info, re.MULTILINE):
                check_x87_slice5_native(fixtures, cc)
                print(f"{len(fixtures)} x87 arithmetic and save-image cases match on {vendor}")
                break
        else:
            raise SystemExit("no recorded x87 profile for this native CPU vendor")
    cases = []
    bodies = []
    seen: set[tuple[str, ...]] = set()
    for _, fixtures in profiles:
        for fixture in fixtures:
            body = render_x87_slice5(fixture)
            term = tuple(body)
            if term not in seen:
                seen.add(term)
                cases.append(fixture.case)
                bodies.append(body)
    family = _Family("X87Slice5", "x87_slice5_case", "x87_slice5_case", "x87_slice5_agrees",
                     cases, render_x87_state)
    family.sync(directory, family.sources(bodies), "recorded AMD and Intel profiles", check=check)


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


_SHARD_SIZE = 1024
_GENERATED = "(* Generated by generate_exec.py. *)"
_NO_HTML = 'val () = HOLFlags.set_trace "TheoryPP.include_html_docs" 0;'


@dataclass(frozen=True)
class _Family:
    name: str
    stem: str
    case_type: str
    agrees: str
    cases: list[ExecCase]
    render: Callable[[ExecCase, Outcome], list[str]]
    harness: str = "x86TestHarness"
    types: str = "x86CaseTypes"
    replay_html: bool = True

    def sources(self, bodies: list[list[str]]) -> dict[str, str]:
        files: dict[str, str] = {}
        replay_preamble = "" if self.replay_html else _NO_HTML + "\n\n"
        root = f"x86{self.name}Test"
        replays = []
        for start in range(0, len(bodies), _SHARD_SIZE):
            number = start // _SHARD_SIZE
            case_theory = f"x86{self.name}Cases{number}"
            test_theory = f"{root}{number}" if len(bodies) > _SHARD_SIZE else root
            replays.append(test_theory)
            end = min(start + _SHARD_SIZE, len(bodies))
            definitions = [
                _GENERATED, f"Theory {case_theory}", f"Ancestors {self.types}", "",
                _NO_HTML, "",
            ]
            for index in range(start, end):
                name = f"{self.stem}_{index}"
                definitions += [
                    f"(* {self.cases[index].name} *)", f"Definition {name}_def[nocompute]:",
                    f"  {name} : {self.case_type} =", *bodies[index], "End", "",
                ]
            files[f"{case_theory}Script.sml"] = "\n".join(definitions)
            files[f"{test_theory}Script.sml"] = (
                f"{_GENERATED}\nTheory {test_theory}\n"
                f"Ancestors {self.harness} {case_theory}\n"
                f"Libs wordsLib x86CaseReplayLib\n\n{replay_preamble}"
                f'val () = x86CaseReplayLib.check (DB.fetch "{case_theory}")\n'
                f'  "{self.stem}" {start} {end - start} ``{self.agrees}``;\n'
            )
        if len(replays) > 1:
            files[f"{root}Script.sml"] = (
                f"{_GENERATED}\nTheory {root}\nAncestors {' '.join(replays)}\n"
            )
        return files

    def sync(self, directory: Path, sources: dict[str, str], backend: str, *, check: bool) -> None:
        shard = re.compile(rf"x86{self.name}(?:Cases|Test)[0-9]*Script\.sml")
        obsolete = sorted(path for path in directory.glob(f"x86{self.name}*Script.sml")
                          if shard.fullmatch(path.name) and path.name not in sources)
        if check:
            if obsolete:
                raise SystemExit(f"obsolete case or replay theories: {', '.join(path.name for path in obsolete)}")
            for name, source in sources.items():
                path = directory / name
                if not path.is_file():
                    raise SystemExit(f"missing {backend} cases or replay file {name}")
                check_generated(path, source, backend)
            print(f"{len(self.cases)} {self.name} execution cases match on {backend}")
            return

        for name, source in sources.items():
            (directory / name).write_bytes(source.encode())
        for path in obsolete:
            path.unlink()


def check_outcomes(cases: list[ExecCase], outcomes: list[Outcome], backend: str, *, check_all_faults: bool) -> None:
    for case, outcome in zip(cases, outcomes, strict=True):
        if (check_all_faults or case.expected_fault is not None) and outcome.fault != case.expected_fault:
            raise SystemExit(f"{case.name}: expected {case.expected_fault} fault, got {outcome.fault}")
        if case.expected_reg is not None:
            register, value = case.expected_reg
            if outcome.fault is not None or outcome.regs[register] != value:
                raise SystemExit(f"{case.name}: {backend} did not produce register {register}={value:#x}")
        if case.expected_xmm is not None:
            register, value = case.expected_xmm
            if outcome.fault is not None or outcome.xmm[register] != value:
                raise SystemExit(f"{case.name}: {backend} did not produce XMM{register}={value:032x}")
        if case.expected_data is not None:
            offset, expected = case.expected_data
            if outcome.fault is not None or outcome.data[offset:offset + len(expected)] != expected:
                raise SystemExit(f"{case.name}: {backend} did not write {expected.hex()}")


def check_scalar_fma_length_bit(cases: list[ExecCase], outcomes: list[Outcome], cc: str) -> None:
    variants = []
    expected = []
    for case, outcome in zip(cases, outcomes, strict=True):
        if case.code[3] & 0xF in (9, 11, 13, 15):
            code = case.code[:2] + bytes((case.code[2] | 4,)) + case.code[3:]
            variants.append(replace(case, code=code))
            expected.append(outcome)
    observed = capture_native(variants, cc, avx=False)
    for case, actual, reference in zip(variants, observed, expected, strict=True):
        if actual != reference:
            raise SystemExit(f"{case.name}: native outcome changed with VEX.L=1")
    print(f"{len(variants)} scalar FMA outcomes match with either VEX.L bit")


def stateless_requirements(case: ExecCase) -> CpuFeature:
    setup = native_setup(case)
    return (case.required_features
            | (CpuFeature.AVX if setup & NativeSetup.YMM else CpuFeature(0))
            | (CpuFeature.FSGSBASE if setup & NativeSetup.SEGMENTS else CpuFeature(0)))


def stateless_outcomes(cases: list[ExecCase], run: NativeCapture) -> list[Outcome | Skipped]:
    outcomes = [parse_native_outcome(line) for line in run.lines]
    for case, outcome in zip(cases, outcomes, strict=True):
        missing = stateless_requirements(case) & ~run.cpu.available
        if isinstance(outcome, Skipped):
            if not missing or outcome.missing != missing:
                raise SystemExit(f"{case.name}: unexpected feature skip {outcome.missing.name}")
        elif missing:
            raise SystemExit(f"{case.name}: expected a feature skip for {missing.name}")
    return outcomes


def report_stateless(cases: list[ExecCase], outcomes: list[Outcome | Skipped], *, label: str) -> None:
    totals = Counter(case.required_features for case in cases)
    skips = Counter(case.required_features for case, outcome in zip(cases, outcomes, strict=True)
                    if isinstance(outcome, Skipped))
    for feature, total in totals.items():
        print(f"{feature.name}: {total - skips[feature]} {label}, {skips[feature]} feature skips")


def check_stateless_outcome(case: ExecCase, outcome: Outcome, backend: str) -> None:
    end = case.entry + len(case.code)
    if outcome.fault is None and outcome.rip != end:
        raise SystemExit(f"{case.name}: stopped at {outcome.rip:#x}, expected {end:#x}")
    if not (is_sha_alignment_probe(case) and outcome.fault is None):
        check_outcomes([case], [outcome], backend, check_all_faults=True)


def capture_stateless(directory: Path, cases: list[ExecCase], cc: str) -> None:
    run = run_native(cases, cc)
    bound = [f"{native_binding(run.cpu, case, line)} {line}"
             for case, line in zip(cases, run.lines, strict=True)]
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "stateless.txt").write_text("\n".join((*run.cpu.record, *bound)) + "\n")
    outcomes = stateless_outcomes(cases, run)
    for case, outcome in zip(cases, outcomes, strict=True):
        if isinstance(outcome, Outcome):
            check_stateless_outcome(case, outcome, "native")
    report_stateless(cases, outcomes, label="recorded native outcomes")


@dataclass(frozen=True)
class StatelessCapture:
    path: Path
    cpu: NativeCpu
    outcomes: list[Outcome | Skipped]


def read_stateless_capture(path: Path, cases: list[ExecCase]) -> StatelessCapture:
    lines = path.read_text().splitlines()
    header_size = len(NativeCpu.PREFIXES)
    cpu = NativeCpu.parse(lines[:header_size])
    outputs = []
    for case, entry in zip(cases, lines[header_size:], strict=True):
        binding, line = entry.split(" ", maxsplit=1)
        if binding != native_binding(cpu, case, line):
            raise SystemExit(f"{path.name}: {case.name}: observation binding differs")
        outputs.append(line)
    return StatelessCapture(path, cpu, stateless_outcomes(cases, NativeCapture(cpu, tuple(outputs))))


def stateless_render(case: ExecCase, outcome: Outcome) -> list[str]:
    return render_avx_fp(case, outcome) if case.avx else render_fp(case, outcome)


@dataclass(frozen=True)
class StatelessSample:
    path: Path
    cpu: NativeCpu
    outcome: Outcome


@dataclass(frozen=True)
class StatelessReplay:
    case: ExecCase
    samples: list[StatelessSample]

    def expected(self, cpu: NativeCpu) -> Outcome:
        if not is_sha_alignment_probe(self.case):
            return self.samples[0].outcome
        vendor_samples = [sample for sample in self.samples if sample.cpu.vendor == cpu.vendor]
        if not vendor_samples:
            raise SystemExit(f"{self.case.name}: no native observation for CPU vendor {cpu.vendor}")
        return next((sample.outcome for sample in vendor_samples if sample.cpu.model == cpu.model),
                    vendor_samples[0].outcome)

    def check_agreement(self) -> None:
        references: dict[str, StatelessSample] = {}
        profiled = is_sha_alignment_probe(self.case)
        for sample in self.samples:
            key = sample.cpu.vendor if profiled else ""
            reference = references.setdefault(key, sample)
            check_stateless_outcome(self.case, sample.outcome, sample.path.name)
            if stateless_render(self.case, reference.outcome) != stateless_render(self.case, sample.outcome):
                raise SystemExit(
                    f"{self.case.name}: native captures {reference.path.name} and {sample.path.name} disagree"
                )
        if profiled and not {"AuthenticAMD", "GenuineIntel"} <= references.keys():
            raise SystemExit(f"{self.case.name}: SHA alignment replay requires both AMD and Intel observations")


def load_stateless(directory: Path, cases: list[ExecCase]) -> list[StatelessReplay]:
    captures = [read_stateless_capture(path, cases) for path in sorted(directory.glob("*.txt"))]
    replays = []
    for index, case in enumerate(cases):
        samples = []
        for capture in captures:
            outcome = capture.outcomes[index]
            if isinstance(outcome, Outcome):
                samples.append(StatelessSample(capture.path, capture.cpu, outcome))
        if not samples:
            raise SystemExit(f"{case.name}: no native observation in {directory}")
        replay = StatelessReplay(case, samples)
        replay.check_agreement()
        replays.append(replay)
    return replays


def check_stateless_live(cases: list[ExecCase], recorded: list[StatelessReplay], cc: str) -> None:
    run = run_native(cases, cc)
    outcomes = stateless_outcomes(cases, run)
    for replay, outcome in zip(recorded, outcomes, strict=True):
        if isinstance(outcome, Outcome):
            check_stateless_outcome(replay.case, outcome, "live native")
            expected = replay.expected(run.cpu)
            if stateless_render(replay.case, outcome) != stateless_render(replay.case, expected):
                raise SystemExit(f"{replay.case.name}: live native outcome differs from the committed observation")
    report_stateless(cases, outcomes, label="live matches")


def render_sha_profile(case: ExecCase, outcome: Outcome) -> list[str]:
    opcode = case.name.split(maxsplit=1)[0].upper()
    unaligned = "T" if outcome.fault is None else "F"
    lines = [f"    (({opcode}, {unaligned}),", *render_fp(case, outcome)]
    lines[-1] += ")"
    return lines


@dataclass(frozen=True)
class _StatelessCase:
    case: ExecCase
    outcome: Outcome


def sync_stateless(directory: Path, cases: list[ExecCase], *, check: bool, live: bool, cc: str) -> None:
    recorded = load_stateless(directory / "stateless-observations", cases)
    if live:
        check_stateless_live(cases, recorded, cc)
    legacy: list[_StatelessCase] = []
    vex: list[_StatelessCase] = []
    sha: list[_StatelessCase] = []
    for replay in recorded:
        case = replay.case
        if is_sha_alignment_probe(case):
            vendors = {sample.cpu.vendor: sample for sample in replay.samples}
            for vendor, sample in vendors.items():
                sha.append(_StatelessCase(replace(case, name=f"{case.name} ({vendor})"), sample.outcome))
        else:
            group = vex if case.avx else legacy
            group.append(_StatelessCase(case, replay.samples[0].outcome))
    families = [
        _Family("StatelessLegacy", "stateless_legacy_case", "fp_case",
                "stateless_legacy_agrees", [row.case for row in legacy], render_fp),
        _Family("StatelessVex", "stateless_vex_case", "avx_fp_case",
                "stateless_vex_agrees", [row.case for row in vex], render_avx_fp),
        _Family("StatelessSha", "stateless_sha_case", "(sha_op # bool) # fp_case",
                "stateless_sha_agrees", [row.case for row in sha], render_sha_profile),
    ]
    for rows, family in zip((legacy, vex, sha), families, strict=True):
        bodies = [family.render(row.case, row.outcome) for row in rows]
        family.sync(directory, family.sources(bodies), "recorded native hardware", check=check)



def sync_evex(directory: Path, *, check: bool, live: bool, cc: str) -> None:
    cases = evex_cases()
    recorded = recorded_replays(directory, cases)
    if live:
        check_live_evex(cases, recorded, cc)
    family = _Family("Evex", "evex_case", "evex_case", "evex_agrees",
                     [replace(row.case, name=row.label) for row in recorded],
                     render_evex, harness="x86EvexReplay", types="x86EvexCaseTypes", replay_html=False)
    sources = family.sources([family.render(row.case, row.outcome) for row in recorded])
    family.sync(directory, sources, "recorded AVX-512 hardware", check=check)


def check_live_evex(cases: list[ExecCase], recorded: list[EvexReplay], cc: str) -> None:
    live = live_capture(cases, cc)
    samples: dict[tuple[str, str], list[EvexReplay]] = {}
    for row in recorded:
        samples.setdefault((row.cpu.vendor, row.case.name), []).append(row)
    for case, outcome in zip(cases, live.outcomes, strict=True):
        if isinstance(outcome, Skipped):
            continue
        rows = samples.get((live.cpu.vendor, case.name), [])
        profiles = [row for row in rows if row.cpu.signature == live.cpu.signature] or rows
        if not profiles or not all(evex_observation_equal(outcome, row) for row in profiles):
            raise ValueError(f"{case.name}: native AVX-512 {live.cpu.vendor} {live.cpu.model} differs from recording")


def evex_observation_equal(outcome: Outcome, row: EvexReplay) -> bool:
    if (outcome.fault, outcome.rip) != (row.outcome.fault, row.outcome.rip):
        return False
    if row.project_fault:
        return True
    mask = OUTCOME_MASK & ~row.case.undefined
    return replace(outcome, flags=outcome.flags & mask) == replace(
        row.outcome, flags=row.outcome.flags & mask)

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=["native", "unicorn"], default="native")
    parser.add_argument("--cc", default="cc", help="C compiler for the native harness")
    suites = parser.add_mutually_exclusive_group()
    suites.add_argument("--fp", action="store_true", help="generate native floating-point cases")
    suites.add_argument("--avx", action="store_true", help="generate native AVX and gather cases")
    suites.add_argument("--avx-fp", action="store_true", help="generate native AVX floating-point cases")
    suites.add_argument("--f16c", action="store_true", help="generate native F16C cases")
    suites.add_argument("--fma", action="store_true", help="generate native FMA cases")
    suites.add_argument("--x87", action="store_true", help="generate native x87 and MMX cases")
    suites.add_argument("--evex", action="store_true", help="check AVX-512 full-state observations")
    suites.add_argument("--stateless", action="store_true", help="check CPUID-gated stateless SIMD cases")
    oracle = parser.add_mutually_exclusive_group()
    oracle.add_argument("--record-native", type=Path, metavar="DIR",
                        help="capture native stateless outcomes to DIR")
    oracle.add_argument("--recorded", action="store_true",
                        help="generate or check stateless cases using committed outcomes without native execution")
    parser.add_argument("--check", action="store_true",
                        help="fail if a committed case or replay theory differs")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    if args.evex:
        if args.backend != "native" or args.record_native:
            parser.error("--evex uses the native backend or --recorded; capture with evex_native.py")
        sync_evex(directory, check=args.check, live=not args.recorded, cc=args.cc)
        return
    if args.stateless or args.recorded or args.record_native:
        process_stateless(args, parser, directory)
        return
    process_standard(args, parser, directory)


def process_stateless(args: argparse.Namespace, parser: argparse.ArgumentParser, directory: Path) -> None:
    if not args.stateless:
        parser.error("--recorded and --record-native require --stateless")
    if args.backend != "native" or (args.record_native and args.check):
        parser.error("--stateless uses native hardware or --recorded, and --record-native does not check files")
    cases = stateless_cases()
    if args.record_native:
        capture_stateless(args.record_native, cases, args.cc)
    else:
        sync_stateless(directory, cases, check=args.check, live=not args.recorded, cc=args.cc)


def process_standard(args: argparse.Namespace, parser: argparse.ArgumentParser, directory: Path) -> None:
    if (args.fp or args.avx or args.avx_fp or args.f16c or args.fma or args.x87) and args.backend != "native":
        parser.error("--fp, --avx, --avx-fp, --f16c, --fma and --x87 require the native backend")
    directory = Path(__file__).resolve().parent
    if args.x87:
        sync_x87_slice5(directory, check=args.check, cc=args.cc)
        families = [_Family("X87", "x87_case", "x87_case", "x87_agrees",
                            x87_cases(), render_x87),
                    _Family("Mmx", "mmx_case", "mmx_case", "mmx_agrees",
                            mmx_cases(), render_mmx)]
    elif args.f16c:
        families = [_Family("F16c", "f16c_case", "avx_fp_case", "avx_fp_agrees",
                            f16c_cases(), render_avx_fp)]
    elif args.fma:
        families = [_Family("Fma", "fma_case", "avx_fp_case", "avx_fp_agrees",
                            fma_cases(), render_avx_fp)]
    elif args.avx_fp:
        families = [_Family("AvxFp", "avx_fp_case", "avx_fp_case", "avx_fp_agrees",
                            avx_fp_cases(), render_avx_fp)]
    elif args.avx:
        families = [_Family("Avx", "avx_case", "avx_case", "avx_agrees", avx_cases(), render_avx),
                    _Family("Gather", "gather_case", "avx_case", "avx_agrees", gather_cases(), render_avx)]
    elif args.fp:
        families = [_Family("Fp", "fp_case", "fp_case", "fp_agrees", fp_cases(), render_fp)]
    else:
        families = [_Family("Exec", "exec_case", "exec_case", "agrees CpuDeFacto",
                            exec_cases(), render_case)]
    cases = [case for family in families for case in family.cases]
    outcomes = (capture_native(cases, args.cc, avx=args.avx)
                if args.backend == "native" else run_unicorn(cases))
    check_outcomes(cases, outcomes, args.backend, check_all_faults=args.fma or args.x87)
    if args.fma:
        check_scalar_fma_length_bit(cases, outcomes, args.cc)
    captured = iter(outcomes)
    for family in families:
        bodies = [family.render(case, next(captured)) for case in family.cases]
        family.sync(directory, family.sources(bodies), args.backend, check=args.check)


if __name__ == "__main__":
    main()
