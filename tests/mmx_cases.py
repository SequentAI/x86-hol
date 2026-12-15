from dataclasses import replace
import struct

from cases import DATA_BASE, MXCSR_RESET, RAX, RDI, RSP, STACK_TOP, ExecCase, X87State

__all__ = ["mmx_cases"]

_PACKED_0F = (
    (0x60, "PUNPCKLBW"), (0x61, "PUNPCKLWD"), (0x62, "PUNPCKLDQ"), (0x63, "PACKSSWB"),
    (0x64, "PCMPGTB"), (0x65, "PCMPGTW"), (0x66, "PCMPGTD"), (0x67, "PACKUSWB"),
    (0x68, "PUNPCKHBW"), (0x69, "PUNPCKHWD"), (0x6A, "PUNPCKHDQ"), (0x6B, "PACKSSDW"),
    (0x74, "PCMPEQB"), (0x75, "PCMPEQW"), (0x76, "PCMPEQD"),
    (0xD1, "PSRLW"), (0xD2, "PSRLD"), (0xD3, "PSRLQ"), (0xD4, "PADDQ"), (0xD5, "PMULLW"),
    (0xD8, "PSUBUSB"), (0xD9, "PSUBUSW"), (0xDA, "PMINUB"), (0xDB, "PAND"),
    (0xDC, "PADDUSB"), (0xDD, "PADDUSW"), (0xDE, "PMAXUB"), (0xDF, "PANDN"),
    (0xE0, "PAVGB"), (0xE1, "PSRAW"), (0xE2, "PSRAD"), (0xE3, "PAVGW"),
    (0xE4, "PMULHUW"), (0xE5, "PMULHW"), (0xE8, "PSUBSB"), (0xE9, "PSUBSW"),
    (0xEA, "PMINSW"), (0xEB, "POR"), (0xEC, "PADDSB"), (0xED, "PADDSW"),
    (0xEE, "PMAXSW"), (0xEF, "PXOR"), (0xF1, "PSLLW"), (0xF2, "PSLLD"),
    (0xF3, "PSLLQ"), (0xF4, "PMULUDQ"), (0xF5, "PMADDWD"), (0xF6, "PSADBW"),
    (0xF8, "PSUBB"), (0xF9, "PSUBW"), (0xFA, "PSUBD"), (0xFB, "PSUBQ"),
    (0xFC, "PADDB"), (0xFD, "PADDW"), (0xFE, "PADDD"),
)
_PACKED_0F38 = (
    (0x00, "PSHUFB"), (0x01, "PHADDW"), (0x02, "PHADDD"), (0x03, "PHADDSW"),
    (0x04, "PMADDUBSW"), (0x05, "PHSUBW"), (0x06, "PHSUBD"), (0x07, "PHSUBSW"),
    (0x08, "PSIGNB"), (0x09, "PSIGNW"), (0x0A, "PSIGND"), (0x0B, "PMULHRSW"),
    (0x1C, "PABSB"), (0x1D, "PABSW"), (0x1E, "PABSD"),
)
_IMMEDIATE_SHIFTS = (
    (0x71, 2, "PSRLW"), (0x71, 4, "PSRAW"), (0x71, 6, "PSLLW"),
    (0x72, 2, "PSRLD"), (0x72, 4, "PSRAD"), (0x72, 6, "PSLLD"),
    (0x73, 2, "PSRLQ"), (0x73, 6, "PSLLQ"),
)


def mmx_cases() -> list[ExecCase]:
    # Start with a nonzero TOP and mixed tags, and non-FFFF high words in
    # both operands. MM0 and MM1 must address physical slots 0 and 1.
    a, b = 0x80FF017F7FFF8000, 0x800F2C0080811700
    physical = (a, b, 0x00000009FFFFFFFA, 0, 0, 0, 0, 0)
    start = X87State(tuple(0x3FFF << 64 | v for v in physical), fsw=3 << 11, tags=0x38)
    pending = replace(start, fcw=0x037B, fsw=start.fsw | 0x8084)
    regs = [0] * 16
    regs[RAX] = 0x0123456789ABCDEF
    regs[RSP] = STACK_TOP
    regs[RDI] = DATA_BASE
    xmm_upper = 0x1122334455667788
    xmm = [xmm_upper << 64 | 0x0123456789ABCDEF] + [0] * 15
    xmm[9] = 0x7FFEDEADBEEF102030405060708090A0
    flags = 0x8D5
    cases: list[ExecCase] = []

    def add(name: str, code: str, *, registers: list[int] | None = None,
            vectors: list[int] | None = None, x87: X87State = start, data: bytes = b"",
            data_prot: str = "rw", mxcsr: int = MXCSR_RESET, expected_fault: str | None = None,
            expected_reg: tuple[int, int] | None = None, expected_xmm: tuple[int, int] | None = None,
            expected_data: tuple[int, bytes] | None = None) -> None:
        cases.append(ExecCase(name, bytes.fromhex(code), registers or regs, flags,
                              xmm=vectors or xmm, x87=x87, data=data, data_prot=data_prot, mxcsr=mxcsr,
                              expected_fault=expected_fault, expected_reg=expected_reg,
                              expected_xmm=expected_xmm, expected_data=expected_data))

    for escape, family in (("0f", _PACKED_0F), ("0f38", _PACKED_0F38)):
        for opcode, name in family:
            base = f"{escape}{opcode:02x}"
            if name.startswith(("PSLL", "PSRL", "PSRA")):
                state = replace(start, st=(start.st[0], 0x3FFF0000000000000003, *start.st[2:]))
                count_or_src = (0x100).to_bytes(8, "little")
            else:
                state = start
                count_or_src = (0xFF017F0180FE0180).to_bytes(8, "little")
            add(f"{name} MM0, MM1", base + "c1", x87=state)
            add(f"{name} MM0, memory", base + "07", data=count_or_src)

    for opcode, digit, name in _IMMEDIATE_SHIFTS:
        add(f"{name} MM0, imm8", f"0f{opcode:02x}{0xc0 | digit << 3:02x}09")

    add("PADDB ignores REX extensions on both MMX registers", "450ffcc1",
        x87=replace(start, fsw=start.fsw | 0x4700))
    add("PADDB extends the memory base with REX.B", "410ffc01",
        registers=[*regs[:9], DATA_BASE, *regs[10:]], data=bytes(range(8)))
    add("PUNPCKLBW reads only four bytes at a page boundary", "0f6007",
        registers=[*regs[:RDI], DATA_BASE + 4092, *regs[RDI + 1:]])
    add("PSHUFW reverses the four words", "0f70c11b")
    add("PSHUFW reads four words from memory", "0f70071b", data=bytes(range(8)))
    add("PALIGNR crosses the MMX operand boundary", "0f3a0fc105")
    add("PALIGNR straddles memory and the destination", "0f3a0f0707", data=bytes(range(8)))
    add("PALIGNR zeros a count past both operands", "0f3a0fc110")
    add("PINSRW uses low two index bits and REX.B for the GPR", "450fc4c90e",
        registers=[*regs[:9], 0x12345678, *regs[10:]])
    add("PINSRW reads a word", "0fc40709", data=b"\x12\x34")
    add("PEXTRW clears the upper GPR and ignores high index bits", "0fc5c0fe", expected_reg=(RAX, 0x017F))
    add("PMOVMSKB extracts eight bits into a zero-extended GPR", "0fd7c0", expected_reg=(RAX, 0xC6))
    add("MOVNTQ stores the physical MMX register", "0fe707", data=bytes(8),
        expected_data=(0, a.to_bytes(8, "little")))
    add("MASKMOVQ stores only selected bytes using EDI", "670ff7c1",
        registers=[*regs[:RDI], 0x9876000000000000 | DATA_BASE, *regs[RDI + 1:]],
        data=bytes(range(16)),
        expected_data=(0, bytes((a >> (8 * i)) & 0xFF if (b >> (8 * i + 7)) & 1 else i for i in range(16))))
    add("MASKMOVQ with a zero mask still enters MMX state", "0ff7c1",
        x87=replace(start, st=(start.st[0], 0x3FFF << 64, *start.st[2:])),
        data=bytes(range(8)), expected_data=(0, bytes(range(8))))
    # On EPYC 7763, the page-fault frame had TOP=0 and FTW=0xff.
    add("MASKMOVQ requires writable memory", "0ff7c1", data=bytes(8), data_prot="r", expected_fault="store")
    add("MOVDQ2Q writes MM0 from XMM9", "f2450fd6c1")
    add("MOVQ2DQ writes XMM8 from MM1", "f3450fd6c1", expected_xmm=(8, b))

    ints = struct.pack("<ii", -6, 9)
    for suffix, prefix, fmt in (("PS", "", "f"), ("PD", "66", "d")):
        to_float = int.from_bytes(struct.pack(f"<2{fmt}", -6, 9), "little")
        if suffix == "PS":
            to_float |= xmm_upper << 64
        convert = prefix + "0f2a"
        add(f"CVTPI2{suffix} takes a pending exception with a register source", convert + "c2",
            x87=pending, expected_fault="x87")
        add(f"CVTPI2{suffix} transitions with a register source", convert + "c2",
            expected_xmm=(0, to_float))
        add(f"CVTPI2{suffix} preserves pending x87 state with a memory source", convert + "07",
            data=ints, x87=pending, expected_xmm=(0, to_float))
        floats = struct.pack(f"<2{fmt}", -1.75, 2.75)
        float_reg = [*xmm[:9], int.from_bytes(floats, "little"), *xmm[10:]]
        for mnemonic, opcode in (("CVT", "2d"), ("CVTT", "2c")):
            name = f"{mnemonic}{suffix}2PI"
            add(f"{name} rounds XMM9 into MM0", prefix + f"450f{opcode}c1", vectors=float_reg)
            add(f"{name} rounds memory into MM0", prefix + f"0f{opcode}07", data=floats)

    add("CVTPS2PI takes a pending x87 exception", "0f2dc1", x87=pending, expected_fault="x87")
    add("CVTPD2PI requires aligned m128", "660f2d4701", data=bytes(24), expected_fault="alignment")
    add("CVTPS2PI masks an invalid result", "0f2d07", data=struct.pack("<II", 0x7FC00000, 0x4F000000))
    add("CVTPI2PS raises precision and preserves the high XMM half", "0f2a07",
        data=struct.pack("<ii", -16777217, 16777219), mxcsr=0x5F80)
    add("PADDB takes a pending x87 exception", "0ffcc1", x87=pending, expected_fault="x87")
    return cases
