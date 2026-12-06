"""Native-only AVX cases. Every register starts with distinct lower and upper halves."""
from dataclasses import replace

from cases import AF, CF, DATA_BASE, OF, PF, RAX, RBX, RDI, RSI, RSP, SF, STACK_TOP, ZF, AvxState, ExecCase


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
    ] + segment_cases()


def segment_cases() -> list[ExecCase]:
    state = AvxState(fs_base=8, gs_base=16)
    data = bytes(range(64))
    wide_base = 0x1234FEDCBA98
    dirty = 0xA00000000

    def case(name: str, code: str, *, rax: int = 0, rbx: int = 0,
             rdi: int = DATA_BASE, rsi: int = DATA_BASE) -> ExecCase:
        regs = [0] * 16
        regs[RAX], regs[RBX], regs[RDI], regs[RSI], regs[RSP] = rax, rbx, rdi, rsi, STACK_TOP
        return ExecCase(name, bytes.fromhex(code), regs, CF | ZF | OF, data=data, avx=state)

    cases = []
    for seg, prefix, offset in (("FS", "64", 8), ("GS", "65", 16)):
        bases = replace(state, fs_base=wide_base) if seg == "FS" else replace(state, gs_base=wide_base)
        rd = "c0" if seg == "FS" else "c8"
        wr = "d0" if seg == "FS" else "d8"
        mask_data = b"\xA5" * 16
        cases += [
            replace(case(f"{seg} ModRM load with 67", prefix + "678a07", rdi=dirty + DATA_BASE),
                    expected_reg=(RAX, offset)),
            replace(case(f"{seg} ModRM store", prefix + "8807", rax=0xE1),
                    expected_data=(offset, b"\xE1")),
            replace(case(f"{seg} moffs64 load", prefix + "a00000200000000000"),
                    expected_reg=(RAX, offset)),
            replace(case(f"{seg} moffs32 store", prefix + "67a200002000", rax=0xE2),
                    expected_data=(offset, b"\xE2")),
            replace(case(f"{seg} XLAT with 67", prefix + "67d7", rax=1, rbx=dirty + DATA_BASE),
                    expected_reg=(RAX, offset + 1)),
            replace(case(f"{seg} MOVS uses flat ES destination", prefix + "67a4",
                         rsi=dirty + DATA_BASE, rdi=dirty + DATA_BASE + 32),
                    expected_data=(32, bytes([offset]))),
            replace(case(f"{seg} MASKMOVDQU with 67", prefix + "67660ff7c1", rdi=dirty + DATA_BASE),
                    xmm=[int.from_bytes(mask_data, "little"), (1 << 128) - 1] + [0] * 14,
                    expected_data=(offset, mask_data)),
            replace(case(f"RD{seg}BASE r32 zero-extends", "f30fae" + rd, rax=0xAAAA55555555AAAA),
                    avx=bases, expected_reg=(RAX, wide_base & 0xFFFFFFFF)),
            replace(case(f"RD{seg}BASE r64", "f3480fae" + rd),
                    avx=bases, expected_reg=(RAX, wide_base)),
            case(f"WR{seg}BASE r32 zero-extends", "f30fae" + wr, rax=0x40000000FEDCBA98),
            case(f"WR{seg}BASE r64", "f3480fae" + wr, rax=0xFFFF800012345678),
        ]
    cases += [
        replace(case("GS after FS on MOV", "64658a07"), expected_reg=(RAX, 16)),
        replace(case("FS after GS on MOV", "65648a07"), expected_reg=(RAX, 8)),
        replace(case("FS base is added after 32-bit address truncation", "64678a07",
                     rdi=dirty + DATA_BASE),
                avx=replace(state, fs_base=0x100000008)),
        replace(case("LEA ignores FS", "6467488d07", rdi=dirty + DATA_BASE),
                expected_reg=(RAX, DATA_BASE)),
        replace(case("STOS ignores FS", "64aa", rax=0xE3), expected_data=(0, b"\xE3")),
        case("SCAS ignores GS", "65ae"),
        replace(case("PUSH ignores FS", "6450", rax=0x1122334455667788), stack_watch=16),
        replace(case("FS BT wraps the bit-string offset before adding the base", "64670fa307",
                     rax=32, rdi=0xFFFFFFFC), avx=replace(state, fs_base=DATA_BASE),
                undefined=OF | SF | AF | PF),
        case("GS override before VEX", "6567c5e9ef4701", rdi=dirty + DATA_BASE),
        case("non-canonical WRFSBASE faults", "f3480faed0", rax=0x4000000000000000),
    ]
    return cases
