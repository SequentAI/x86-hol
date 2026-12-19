"""Inputs for native F16C conformance tests."""

from cases import CpuFeature, AvxState, DATA_BASE, ExecCase, MXCSR_RESET, OF, RDI, RSP, STACK_TOP, vex
from fp_cases import packed


def f16c_cases() -> list[ExecCase]:
    cases: list[ExecCase] = []

    def add(name: str, code: bytes, source: int = 0, *, mxcsr: int = MXCSR_RESET,
            data: bytes = b"", expected: int | None = None, fault: str | None = None) -> None:
        regs = [0] * 16
        regs[RSP], regs[RDI] = STACK_TOP, DATA_BASE
        xmm = [packed(64, 0xBAD, 0xBAD), 0, 0, source & ((1 << 128) - 1), *([0] * 12)]
        avx = AvxState((0xBAD, 0, 0, source >> 128, *([0] * 12)))
        cases.append(ExecCase(name, code, regs, OF, data=data, xmm=xmm, mxcsr=mxcsr,
                              avx=avx, required_features=CpuFeature.F16C, expected_fault=fault,
                              expected_xmm=None if expected is None else (0, expected)))

    def widen(wide: bool = False, *, memory: bool = False) -> bytes:
        prefix = vex(2, 1, 0, 0, 0, 0, 0, int(wide))
        return prefix + (b"\x13\x47\x01" if memory else b"\x13\xc3")

    def narrow(imm: int, wide: bool = False, *, memory: bool = False) -> bytes:
        prefix = vex(3, 1, 0, 0, 0, 0, 0, int(wide))
        return prefix + (b"\x1d\x5f\x01" if memory else b"\x1d\xd8") + bytes((imm,))

    add("vcvtph2ps widens the least half subnormal with DAZ enabled",
        widen(), 1, mxcsr=MXCSR_RESET | (1 << 6), expected=0x33800000)
    add("vcvtps2ph keeps the least half subnormal with FTZ enabled",
        narrow(0), 0x33800000, mxcsr=MXCSR_RESET | (1 << 15), expected=1)

    add("vcvtps2ph keeps an inexact half subnormal with FTZ enabled",
        narrow(0), 0x33A00000, mxcsr=MXCSR_RESET | (1 << 15))

    halves = packed(16, 0x8000, 0x7C00, 0xFE12, 0x03FF, 0x7D23, 0xBC01, 0x0400, 0x8001)
    singles = packed(32, 0x3F801000, 0xBF801000, 0x3F803000, 0x80000000,
                     0x47800000, 0xC7800000, 0x33000000, 0xB3000000)
    for wide in (False, True):
        size = 16 if wide else 8
        width = 256 if wide else 128
        add(f"vcvtph2ps {width} from register", widen(wide), halves, mxcsr=MXCSR_RESET | 4)
        add(f"vcvtph2ps {width} from unaligned memory", widen(wide, memory=True),
            data=b"\xA5" + halves.to_bytes(16, "little")[:size] + b"\xC3")
        add(f"vcvtps2ph {width} to unaligned memory", narrow(0, wide, memory=True), singles,
            data=b"\xA5" * (size + 2))
        for mode in range(4):
            add(f"vcvtps2ph {width} with immediate rounding mode {mode}",
                narrow(mode, wide), singles, mxcsr=MXCSR_RESET | (3 - mode) << 13 | 4)
    add("vcvtph2ps raises invalid for a lower-half SNaN", widen(True), 0x7C01)
    add("vcvtps2ph combines lower-half invalid and upper-half overflow",
        narrow(0, True), 0x7F800001 | (0x47800000 << 128))
    for mode in range(4):
        add(f"vcvtps2ph takes rounding mode {mode} from MXCSR",
            narrow(0xFF, True), singles, mxcsr=MXCSR_RESET | mode << 13)
    add("vcvtps2ph preserves NaN payload and sign, quiets SNaN, and preserves infinities",
        narrow(0), packed(32, 0xFFC22000, 0x7F800001, 0x7F800000, 0xFF800000))
    for daz in (False, True):
        add(f"vcvtps2ph single subnormals with DAZ {int(daz)}", narrow(2),
            packed(32, 1, 0x807FFFFF), mxcsr=MXCSR_RESET | int(daz) << 6)
    add("vcvtph2ps faults on an unmasked SNaN in the upper half", widen(True),
        0x7C01 << 64, mxcsr=MXCSR_RESET & ~(1 << 7), fault="simd")
    add("vcvtps2ph faults on unmasked overflow in the upper half", narrow(0, True),
        0x47800000 << 128, mxcsr=MXCSR_RESET & ~(1 << 10), fault="simd")
    return cases
