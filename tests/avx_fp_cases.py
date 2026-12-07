"""Inputs for native VEX floating-point conformance tests."""
import struct

from cases import AvxState, CF, DATA_BASE, ExecCase, LaneApproximation, MXCSR_RESET, OF, RAX, RDI, RSP, STACK_TOP
from cases import vex as vex_prefix


def packed(bits: int, *lanes: float) -> int:
    return int.from_bytes(struct.pack("<" + ("d" if bits == 64 else "f") * len(lanes), *lanes),
                          "little")


def vex(opcode: int, pp: int, *, vl256: bool = False, source: int = 0, opcode_map: int = 1,
        w: bool = False, modrm: bytes = b"\xc3", immediate: int | None = None) -> bytes:
    prefix = vex_prefix(opcode_map, pp, w, source, 0, 0, 0, vl256)
    code = prefix + bytes((opcode,)) + modrm
    return code if immediate is None else code + bytes((immediate,))


def avx_fp_cases() -> list[ExecCase]:
    cases: list[ExecCase] = []
    low_mask = (1 << 128) - 1
    left_ps = packed(32, 1, 2, 4, 8, 16, 32, 64, 128)
    right_ps = packed(32, 4, 9, 16, 25, 36, 49, 64, 81)
    left_pd = packed(64, 1, 2, 4, 8)
    right_pd = packed(64, 4, 9, 16, 25)
    fractional_ps = packed(32, -1.5, 2.5, -3.5, 4.5, -5.5, 6.5, -7.5, 8.5)
    fractional_pd = packed(64, -1.5, 2.5, -3.5, 4.5)

    def add(name: str, code: bytes, *, left: int = left_ps, right: int = right_ps,
            mxcsr: int = MXCSR_RESET, data: bytes = b"", page_tail: int = 0,
            rax: int = 0xF1234567FFFFFFFF, fault: str | None = None,
            approx: tuple[LaneApproximation, ...] = ()) -> None:
        regs = [0] * 16
        regs[RSP], regs[RDI], regs[RAX] = STACK_TOP, DATA_BASE, rax
        if page_tail:
            regs[RDI] += 4096 - page_tail
        xmm = [0xD1, 0xD2, left & low_mask, right & low_mask, *([0] * 12)]
        avx = AvxState((0xBAD, 0xD3, left >> 128, right >> 128, *([0] * 12)))
        cases.append(ExecCase(name, code, regs, CF | OF, data=data, xmm=xmm, mxcsr=mxcsr,
                              avx=avx, ymm0_approximations=approx, expected_fault=fault))

    for fmt, pp, bits, scalar in (("ps", 0, 32, False), ("pd", 1, 64, False),
                                  ("ss", 2, 32, True), ("sd", 3, 64, True)):
        left, right = (left_pd, right_pd) if bits == 64 else (left_ps, right_ps)
        for vl256 in (False,) if scalar else (False, True):
            width = 256 if vl256 else 128
            for name, op in (("add", 0x58), ("mul", 0x59), ("sub", 0x5C), ("div", 0x5E),
                             ("sqrt", 0x51), ("min", 0x5D), ("max", 0x5F)):
                source = 0 if name == "sqrt" and not scalar else 2
                add(f"v{name}{fmt} {width}", vex(op, pp, vl256=vl256, source=source),
                    left=left, right=right)
            round_op = 0x08 + (2 if scalar else 0) + (bits == 64)
            add(f"vround{fmt} {width} suppresses precision and rounds down",
                vex(round_op, 1, opcode_map=3, vl256=vl256, source=2 if scalar else 0,
                    immediate=9), left=left, right=fractional_pd if bits == 64 else fractional_ps)
            if fmt != "ps" or not vl256:
                add(f"vcmp{fmt} {width} uses ordered greater-than",
                    vex(0xC2, pp, vl256=vl256, source=2, immediate=30), left=right, right=left)

    for predicate in range(32):
        add(f"vcmpps 256 predicate {predicate}",
            vex(0xC2, 0, vl256=True, source=2, immediate=predicate | 0x80),
            left=packed(32, 1, 2, 3, 4, float("nan"), 6, 8, 8),
            right=packed(32, 2, 2, 2, 4, 1, 7, 7, 8), mxcsr=MXCSR_RESET | 4)

    for wide, suffix, left, right in ((False, "ss", left_ps, right_ps),
                                      (True, "sd", left_pd, right_pd)):
        for op, name in ((0x2E, "ucomis"), (0x2F, "comis")):
            low_nan = packed(64 if wide else 32, float("nan"))
            add(f"v{name}{suffix[-1]} on QNaN",
                vex(op, int(wide), modrm=b"\xd3"), left=low_nan, right=right)
        pp = 3 if wide else 2
        add(f"vcvtsi2{suffix} merges from vvvv",
            vex(0x2A, pp, source=2, modrm=b"\xc0"), left=left)
        add(f"vcvtsi2{suffix} with a 64-bit integer",
            vex(0x2A, pp, source=2, w=True, modrm=b"\xc0"), left=left)
        for truncate, op in ((False, 0x2D), (True, 0x2C)):
            for w in (False, True):
                add(f"vcvt{'t' if truncate else ''}{suffix}2si {'r64' if w else 'r32'}",
                    vex(op, pp, w=w), right=packed(64 if wide else 32, -1.75))

    add("vcvtss2sd preserves the qword from vvvv", vex(0x5A, 2, source=2), left=left_pd)
    add("vcvtsd2ss preserves three dwords from vvvv", vex(0x5A, 3, source=2),
        right=packed(64, 1.1))

    for vl256 in (False, True):
        width = 256 if vl256 else 128
        for pp, left, right, fmt in ((3, left_ps, right_ps, "ps"), (1, left_pd, right_pd, "pd")):
            for op, name in ((0x7C, "hadd"), (0x7D, "hsub"), (0xD0, "addsub")):
                add(f"v{name}{fmt} {width} applies per half",
                    vex(op, pp, vl256=vl256, source=2), left=left, right=right)
        add(f"vdpps {width} applies its mask per half",
            vex(0x40, 1, vl256=vl256, source=2, opcode_map=3, immediate=0xB5))
        integer_src = int.from_bytes(struct.pack("<8i", -1, 2, -3, 4, -5, 6, -7, 8), "little")
        for name, op, pp, right in (
            ("ps2pd", 0x5A, 0, right_ps), ("pd2ps", 0x5A, 1, packed(64, 1.1, 2.2, 3.3, 4.4)),
            ("dq2ps", 0x5B, 0, integer_src), ("dq2pd", 0xE6, 2, integer_src),
            ("ps2dq", 0x5B, 1, packed(32, 1.75, -2.75, 3.75, -4.75, 5.75, -6.75, 7.75, -8.75)),
            ("tps2dq", 0x5B, 2, packed(32, 1.75, -2.75, 3.75, -4.75, 5.75, -6.75, 7.75, -8.75)),
            ("pd2dq", 0xE6, 3, packed(64, 1.75, -2.75, 3.75, -4.75)),
            ("tpd2dq", 0xE6, 1, packed(64, 1.75, -2.75, 3.75, -4.75)),
        ):
            add(f"vcvt{name} {width}", vex(op, pp, vl256=vl256), right=right)

    add("vdppd xmm selects products and result lanes", vex(0x41, 1, source=2, opcode_map=3,
                                                            immediate=0x31),
        left=left_pd, right=right_pd)
    add("vroundsd takes rounding from MXCSR and raises precision",
        vex(0x0B, 1, source=2, opcode_map=3, immediate=4),
        left=left_pd, right=fractional_pd, mxcsr=0x5F80)
    add("vcvtps2pd ymm reads only 16 unaligned bytes",
        vex(0x5A, 0, vl256=True, modrm=b"\x47\x01"), data=b"\x00" + struct.pack("<4f", 1, 2, 3, 4))
    add("vcvtdq2pd ymm reads 16 bytes at the page boundary",
        vex(0xE6, 2, vl256=True, modrm=b"\x07"), page_tail=16)
    add("vaddps ymm faults on a missing upper memory half",
        vex(0x58, 0, vl256=True, source=2, modrm=b"\x07"), page_tail=16, fault="load")
    add("vdivps ymm raises divide-by-zero only in the upper half",
        vex(0x5E, 0, vl256=True, source=2), right=packed(32, 1, 2, 4, 8, 0, 32, 64, 128))
    add("vdivps ymm faults with divide-by-zero unmasked in the upper half",
        vex(0x5E, 0, vl256=True, source=2), right=packed(32, 1, 2, 4, 8, 0, 32, 64, 128),
        mxcsr=MXCSR_RESET & ~(1 << 9), fault="simd")
    add("vcmpss faults on an unmasked signalling comparison of QNaN",
        vex(0xC2, 2, source=2, immediate=16), right=packed(32, float("nan")),
        mxcsr=MXCSR_RESET & ~(1 << 7), fault="simd")
    add("vldmxcsr loads rounding and sticky flags", vex(0xAE, 0, modrm=b"\x57\x01"),
        data=b"\x00" + (0x3F85).to_bytes(4, "little"))
    add("vstmxcsr saves rounding and sticky flags", vex(0xAE, 0, modrm=b"\x5F\x01"),
        data=b"\xFF" * 6, mxcsr=0x3F85)

    approx_low = packed(32, 3, 0.0, -0.0, float("inf"))
    for name, op, lower, upper_input, upper in (
        ("rcp", 0x53, LaneApproximation(0, 1 / 3, 0x3EAAA800), -3,
         LaneApproximation(4, -1 / 3, 0xBEAAA800)),
        ("rsqrt", 0x52, LaneApproximation(0, 1 / 3 ** 0.5, 0x3F13C800), 4,
         LaneApproximation(4, 0.5, 0x3EFFF800)),
    ):
        for fmt, pp, vl256, source in (("ss", 2, False, 2), ("ps 128", 0, False, 0),
                                       ("ps 256", 0, True, 0)):
            approx_high = packed(32, upper_input if vl256 else -0.0, float("-inf"), 0.0, float("inf"))
            add(f"v{name}{fmt} preserves MXCSR", vex(op, pp, vl256=vl256, source=source),
                right=approx_low | (approx_high << 128), mxcsr=0x3F85,
                approx=(lower, upper) if vl256 else (lower,))
    add("vdivps ymm combines lower-half precision with upper-half divide-by-zero",
        vex(0x5E, 0, vl256=True, source=2), right=packed(32, 3, 2, 4, 8, 0, 32, 64, 128))
    add("vcvtpd2ps ymm raises precision only in the lower half", vex(0x5A, 1, vl256=True),
        right=packed(64, 1.1, 2, 3, 4))
    add("vcvtpd2ps ymm raises precision only in the upper half", vex(0x5A, 1, vl256=True),
        right=packed(64, 1, 2, 3.3, 4))
    add("vcmpss sets sticky invalid on a masked signalling comparison of QNaN",
        vex(0xC2, 2, source=2, immediate=16), right=packed(32, float("nan")))
    return cases
