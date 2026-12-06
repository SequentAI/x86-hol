"""Native-only AVX cases. Every register starts with distinct lower and upper halves."""
from cases import CF, DATA_BASE, OF, RDI, RSP, STACK_TOP, ZF, AvxState, ExecCase


def avx_cases() -> list[ExecCase]:
    xmm = [int.from_bytes(bytes(range(16 * i, 16 * (i + 1))), "little") for i in range(16)]
    ymmh = tuple(int.from_bytes(bytes((i * i + 7 * j + 128) % 256 for j in range(16)), "little")
                 for i in range(16))
    state = AvxState(ymmh, 0x200008, 0x200010)
    data = bytes(range(33))  # starts at DATA_BASE; the VEX reads start one byte in

    def case(name: str, code: str, *, avx2: bool = False, end_of_page: bool = False) -> ExecCase:
        regs = [0] * 16
        regs[RSP] = STACK_TOP
        regs[RDI] = DATA_BASE + (4096 - 16 if end_of_page else 0)
        return ExecCase(name, bytes.fromhex(code), regs, CF | ZF | OF, xmm=xmm,
                        data=data, avx=state, needs_avx2=avx2)

    return [
        case("legacy pxor preserves upper halves", "660fefc1"),
        case("vpxor xmm clears its upper half (C5, extended destination)", "c569efcb"),
        case("vpxor ymm writes both halves (C4, three extended registers)", "c4412defcb", avx2=True),
        case("vpxor xmm reads unaligned memory", "c5e9ef4701"),
        case("vpxor ymm reads unaligned memory", "c5edef4701", avx2=True),
        case("vpxor ymm faults when the upper half is unreadable", "c5edef07", avx2=True, end_of_page=True),
        case("vpblendw xmm reuses the immediate lane mask", "c4e3690ec3a5"),
        case("vpblendw ymm applies the immediate mask to both halves", "c4e36d0ec3a5", avx2=True),
        case("vzeroupper leaves the lower halves intact", "c5f877"),
        case("vzeroall clears both halves", "c5fc77"),
    ]
