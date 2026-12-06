"""Native-only AVX cases. Every register starts with distinct lower and upper halves."""
from dataclasses import replace

from cases import CF, DATA_BASE, OF, RAX, RDI, RSP, STACK_TOP, ZF, AvxState, ExecCase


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

    fs_offset = replace(state, fs_base=8)
    fs_read = replace(state, fs_base=0x1234FEDCBA98)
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
        # LLVM reports DS for the first order and rejects 66-prefixed EAX.
        # Check those sequences against native execution.
        replace(case("DS after FS on MOV", "643e8a0790"),
                avx=fs_offset, single=False, expected_reg=(RAX, 8)),
        replace(case("DS before FS on MOV", "3e648a07"), avx=fs_offset, expected_reg=(RAX, 8)),
        replace(case("66-prefixed RDFSBASE writes EAX", "66f30faec090"),
                avx=fs_read, single=False, expected_reg=(RAX, 0xFEDCBA98)),
    ]
