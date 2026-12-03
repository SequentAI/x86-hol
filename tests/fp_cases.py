import struct
from collections.abc import Callable

from cases import DATA_BASE, FLAG_MASK, MXCSR_RESET, RAX, RCX, RSP, STACK_TOP, ExecCase


def fp_cases() -> list[ExecCase]:
    cases: list[ExecCase] = []

    def add(name: str, code: str, a: int = 0, b: int = 0, *,
            mxcsr: int = MXCSR_RESET, data: bytes = b"", offset: int = 0,
            data_prot: str = "rw", single: bool = True, rcx: int = 0) -> None:
        regs = [0] * 16
        regs[RAX], regs[RCX], regs[RSP] = DATA_BASE + offset, rcx, STACK_TOP
        xmm = [a, b] + [0] * 14
        cases.append(ExecCase(name, bytes.fromhex(code), regs, FLAG_MASK, data=data,
                              xmm=xmm, mxcsr=mxcsr, data_prot=data_prot, single=single))

    control = (0xDFC5).to_bytes(4, "little")
    add("ldmxcsr from unaligned m32, then stmxcsr", "0f ae 10 0f ae 58 04",
        data=bytes(1) + control + bytes(4), offset=1, single=False)
    add("stmxcsr to unaligned m32 with masks clear", "0f ae 18",
        mxcsr=0xE045, data=bytes(5), offset=1)
    add("ldmxcsr from unreadable m32", "0f ae 10", data=control, data_prot="")
    add("stmxcsr to unwritable m32", "0f ae 18", data=control, data_prot="r")

    for suffix, prefix, bits, scalar in (
        ("ps", "", 32, False), ("pd", "66", 64, False),
        ("ss", "f3", 32, True), ("sd", "f2", 64, True),
    ):
        frac = 23 if bits == 32 else 52
        neg_zero = 1 << (bits - 1)
        infinity = neg_zero - (1 << frac)
        qnan = infinity | (1 << (frac - 1)) | 3
        snan = infinity | 5
        neg_sub = neg_zero | 1
        one = ((1 << (bits - frac - 2)) - 1) << frac
        upper = (0x123456789ABCDEF0123456789ABCDEF0 >> bits) << bits

        # Scalar forms must preserve the upper lanes. Packed forms also test
        # a denormal and an invalid operand in different lanes.
        left = upper | qnan if scalar else qnan | (1 << bits)
        right = 1 if scalar else 1 | (one << bits)
        normal_left = upper | neg_zero if scalar else neg_zero | (one << bits)
        normal_right = 0 if scalar else (neg_zero | (one - 1)) << bits
        for imm in range(8):
            add(f"cmp{suffix} predicate {imm} with NaN", f"{prefix} 0f c2 c1 {imm:02x}",
                left, right, mxcsr=MXCSR_RESET | 0x20)
            add(f"cmp{suffix} predicate {imm} on ordered operands", f"{prefix} 0f c2 c1 {imm:02x}",
                normal_left, normal_right)
            if scalar:
                for desc, a, b in (("less", neg_zero | one, one), ("greater", one, neg_zero | one)):
                    add(f"cmp{suffix} predicate {imm} with destination {desc}",
                        f"{prefix} 0f c2 c1 {imm:02x}", upper | a, b)
        src = (neg_sub | (snan << bits)) if not scalar else neg_sub
        add(f"cmp{suffix} memory source with DAZ", f"{prefix} 0f c2 00 04",
            normal_left, mxcsr=MXCSR_RESET | 0x40,
            data=bytes(1 if scalar else 0) + src.to_bytes(bits // 8 if scalar else 16, "little"),
            offset=1 if scalar else 0)

        for op, opcode in (("min", "5d"), ("max", "5f")):
            mnemonic = op + suffix
            register_code = f"{prefix} 0f {opcode} c1"
            add(f"{mnemonic} selects second signed zero", register_code,
                upper, neg_zero)
            add(f"{mnemonic} compares infinities", register_code,
                upper | (neg_zero | infinity), infinity)
            add(f"{mnemonic} selects second SNaN unchanged", register_code,
                upper | one, snan)
            add(f"{mnemonic} with NaN and a denormal", register_code,
                upper | qnan, neg_sub)
            add(f"{mnemonic} with NaN and a denormal under DAZ", register_code,
                upper | qnan, neg_sub, mxcsr=MXCSR_RESET | 0x40)
            add(f"{mnemonic} with denormal and normal", register_code,
                upper | neg_sub, one)
            if not scalar:
                add(f"{mnemonic} compares upper lanes from m128", f"{prefix} 0f {opcode} 00",
                    upper, data=(one << (128 - bits)).to_bytes(16, "little"))

        if scalar:
            comis_prefix = "" if bits == 32 else "66"
            for op, opcode in (("ucomis", "2e"), ("comis", "2f")):
                mnemonic = op + suffix[-1]
                for label, a, b in (
                    ("equal signed zeros", neg_zero, 0), ("less", neg_zero | one, one),
                    ("greater", infinity, one), ("QNaN with subnormal", qnan, 1),
                    ("SNaN second", one, snan), ("subnormal with zero", neg_sub, 0),
                ):
                    add(f"{mnemonic} {label}", f"{comis_prefix} 0f {opcode} c1", upper | a, b)
                add(f"{mnemonic} unaligned source under DAZ", f"{comis_prefix} 0f {opcode} 00",
                    0, data=b"\0" + neg_sub.to_bytes(bits // 8, "little"), offset=1,
                    mxcsr=MXCSR_RESET | 0x40)
        else:
            add(f"cmp{suffix} unaligned m128 faults", f"{prefix} 0f c2 00 00",
                data=bytes(17), offset=1)
            add(f"min{suffix} unreadable m128 faults", f"{prefix} 0f 5d 00",
                data=bytes(16), data_prot="")

    add_binary64_cases(add)
    return cases


def add_binary64_cases(add: Callable[..., None]) -> None:
    def f64(value: float) -> int:
        return int.from_bytes(struct.pack("<d", value), "little")

    high = 0x123456789ABCDEF0 << 64
    sign = 1 << 63
    inf = 0x7FF0000000000000
    qnan, snan = inf | 0x8000000000034, inf | 0x45
    minimum_normal = 1 << 52
    maximum_finite = inf - 1
    half_ulp = f64(2 ** -53)
    for rc, mode in enumerate(("nearest", "downward", "upward", "toward zero")):
        csr = MXCSR_RESET | (rc << 13)
        for label, opcode, a, b in (
            ("addsd positive tie", "58", f64(1), half_ulp),
            ("addsd negative tie", "58", f64(-1), sign | half_ulp),
            ("subsd cancels", "5c", f64(1), f64(1)),
            ("mulsd overflow", "59", maximum_finite, f64(2)),
            ("mulsd negative overflow", "59", sign | maximum_finite, f64(2)),
            ("mulsd tiny inexact", "59", minimum_normal, f64(0.5) - 1),
            ("divsd recurring fraction", "5e", f64(-1), f64(3)),
            ("sqrtsd irrational", "51", qnan, f64(2)),
        ):
            add(f"{label} {mode}", f"f2 0f {opcode} c1", high | a, b, mxcsr=csr)
        add(f"cvtsi2sd r64 inexact {mode}", "f2 48 0f 2a c1", high, mxcsr=csr, rcx=(1 << 53) + 1)
        add(f"cvtsd2si r64 tie {mode}", "f2 48 0f 2d c1", b=f64(-2.5), mxcsr=csr)
        add(f"cvtpd2dq two ties {mode}", "f2 0f e6 c1", high, f64(-1.5) << 64 | f64(2.5), mxcsr=csr)

    for label, opcode, a, b, control_bits in (
        ("addsd two NaNs", "58", qnan, sign | snan, 0),
        ("subsd quiet NaN keeps sign", "5c", f64(1), sign | qnan, 0),
        ("addsd NaN suppresses DE", "58", snan, 1, 0),
        ("addsd negative zero and DAZ", "58", sign, sign | 1, 0x40),
        ("subsd equal infinities", "5c", inf, inf, 0),
        ("mulsd zero times infinity", "59", 0, inf, 0),
        ("mulsd exact tiny", "59", sign | minimum_normal, f64(0.5), 0),
        ("mulsd exact tiny with FTZ", "59", sign | minimum_normal, f64(0.5), 0x8000),
        ("mulsd inexact tiny with FTZ", "59", minimum_normal, f64(0.5) - 1, 0x8000),
        ("mulsd FTZ near minimum normal upward", "59", minimum_normal + 1, f64(1) - 2, 0xC000),
        ("mulsd FTZ near minimum normal downward", "59", minimum_normal + 1, f64(1) - 2, 0xA000),
        ("mulsd exact subnormal input", "59", 1, f64(2), 0),
        ("divsd denormal by zero", "5e", 1, sign, 0),
        ("divsd denormal by zero with DAZ", "5e", 1, sign, 0x40),
        ("divsd infinity by infinity", "5e", inf, inf, 0),
        ("divsd finite by infinity", "5e", f64(2), sign | inf, 0),
        ("sqrtsd negative qnan", "51", 0, sign | qnan, 0),
        ("sqrtsd negative zero", "51", 0, sign, 0),
        ("sqrtsd negative", "51", 0, f64(-4), 0),
        ("sqrtsd negative subnormal", "51", 0, sign | 1, 0),
        ("sqrtsd exact despite sticky flags", "51", 0, f64(4), 0x3F),
    ):
        add(label, f"f2 0f {opcode} c1", high | a, b, mxcsr=MXCSR_RESET | control_bits)

    add("addsd reads unaligned m64", "f2 0f 58 00", high | f64(1),
        data=bytes(1) + f64(2).to_bytes(8, "little"), offset=1)
    add("addsd reads m64 at page end", "f2 0f 58 00", high | f64(1), offset=0x1000 - 8)
    add("sqrtsd unreadable m64 faults", "f2 0f 51 00", data=bytes(8), data_prot="")
    add("cvtsi2sd negative r32", "f2 0f 2a c1", high, rcx=0xFFFFFFFF)
    add("cvtsi2sd negative m64", "f2 48 0f 2a 00", high,
        data=(-0x20000000000001).to_bytes(8, "little", signed=True))
    add("cvtsd2si negative r32 zero-extends", "f2 0f 2d c1", b=f64(-2))
    add("cvtsd2si valid int32 minimum", "f2 0f 2d c1", b=f64(-(1 << 31)))
    add("cvtsd2si int32 overflow after rounding", "f2 0f 2d c1", b=f64((1 << 31) - 0.5))
    add("cvttsd2si int64 minimum", "f2 48 0f 2c c1", b=f64(-(1 << 63)))
    add("cvttsd2si int64 overflow", "f2 48 0f 2c c1", b=f64(1 << 63))
    add("cvttsd2si negative truncation ignores RC", "f2 0f 2c c1", b=f64(-1.75),
        mxcsr=MXCSR_RESET | 0x2000)
    add("cvtsd2si converts subnormal upward", "f2 0f 2d c1", b=1, mxcsr=MXCSR_RESET | 0x4000)
    add("cvttsd2si truncates subnormal", "f2 0f 2c c1", b=1)
    add("cvtsd2si DAZ clears subnormal before rounding", "f2 0f 2d c1", b=1,
        mxcsr=MXCSR_RESET | 0x4040)
    add("cvtpd2dq invalid and inexact across lanes", "f2 0f e6 c1",
        high, qnan << 64 | f64(-1.25))
    add("cvttpd2dq truncates aligned m128 and clears high half", "66 0f e6 00", high,
        data=(f64(-2.75) << 64 | f64(1.75)).to_bytes(16, "little"), mxcsr=MXCSR_RESET | 0x4000)
    add("cvtpd2dq unaligned m128 faults", "f2 0f e6 00", data=bytes(17), offset=1)
    add("cvtdq2pd takes low two signed dwords", "f3 0f e6 c1", high,
        high | (0x80000000 << 32) | 0x7FFFFFFF)
    add("cvtdq2pd reads unaligned m64", "f3 0f e6 00", high,
        data=bytes(1) + (0x80000000FFFFFFFF).to_bytes(8, "little"), offset=1)
    add("cvtdq2pd reads m64 at page end", "f3 0f e6 00", high, offset=0x1000 - 8)
