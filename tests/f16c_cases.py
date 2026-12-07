"""Inputs for native F16C conformance tests."""

from cases import AvxFeature, AvxState, DATA_BASE, ExecCase, MXCSR_RESET, RDI, RSP, STACK_TOP, vex_reg


def f16c_cases() -> list[ExecCase]:
    cases: list[ExecCase] = []

    def add(name: str, code: bytes, source: int, *, mxcsr: int,
            expected: int | None = None) -> None:
        regs = [0] * 16
        regs[RSP], regs[RDI] = STACK_TOP, DATA_BASE
        xmm = [0xBAD, 0, 0, source & ((1 << 128) - 1), *([0] * 12)]
        avx = AvxState((0xBAD, 0, 0, source >> 128, *([0] * 12)))
        cases.append(ExecCase(name, code, regs, 0, xmm=xmm, mxcsr=mxcsr,
                              avx=avx, avx_features=AvxFeature.F16C,
                              expected_xmm=None if expected is None else (0, expected)))

    widen = vex_reg(2, 1, 0, 0x13, 0, 0, 3)
    narrow = vex_reg(3, 1, 0, 0x1D, 3, 0, 0) + b"\x00"
    add("vcvtph2ps widens the least half subnormal with DAZ enabled",
        widen, 1, mxcsr=MXCSR_RESET | (1 << 6), expected=0x33800000)
    add("vcvtps2ph keeps the least half subnormal with FTZ enabled",
        narrow, 0x33800000, mxcsr=MXCSR_RESET | (1 << 15), expected=1)
    return cases
