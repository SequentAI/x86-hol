import math
import struct
from collections.abc import Callable

from cases import DATA_BASE, FLAG_MASK, MXCSR_RESET, RAX, RCX, RSP, STACK_TOP, ExecCase, LaneApproximation


def fp_cases() -> list[ExecCase]:
    cases: list[ExecCase] = []

    def add(name: str, code: str, a: int = 0, b: int = 0, *,
            mxcsr: int = MXCSR_RESET, data: bytes = b"", offset: int = 0,
            data_prot: str = "rw", single: bool = True, rcx: int = 0, rax: int | None = None,
            approximations: tuple[LaneApproximation, ...] = ()) -> None:
        regs = [0] * 16
        regs[RAX] = DATA_BASE + offset if rax is None else rax
        regs[RCX], regs[RSP] = rcx, STACK_TOP
        xmm = [a, b] + [0] * 14
        cases.append(ExecCase(name, bytes.fromhex(code), regs, FLAG_MASK, data=data,
                              xmm=xmm, mxcsr=mxcsr, data_prot=data_prot, single=single,
                              ymm0_approximations=approximations))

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
    add_packed_arithmetic_cases(add)
    add_conversion_cases(add)
    add_approximation_cases(add)
    return cases


def add_approximation_cases(add: Callable[..., None]) -> None:
    upper = 0x123456789ABCDEF01234567800000000
    sign, inf = 0x80000000, 0x7F800000
    qnan, snan = 0x7FC01234, 0xFF805678
    three, negative_three = f32(3), f32(-3)
    sticky = 0x25

    # Generation and replay both check the error bound and render the
    # recorded AMD EPYC 9V74 approximation bits.
    for op, opcode, normals, approximations in (
        ("rcp", "53", (three, negative_three, 0x7F7FFFFF, 0xFF7FFFFF),
         (LaneApproximation(0, 1 / 3, 0x3EAAA800), LaneApproximation(1, -1 / 3, 0xBEAAA800))),
        ("rsqrt", "52", (three, f32(4), f32(9), negative_three),
         (LaneApproximation(0, 1 / math.sqrt(3), 0x3F13C800),
          LaneApproximation(1, 0.5, 0x3EFFF800), LaneApproximation(2, 1 / 3, 0x3EAAA800))),
    ):
        add(f"{op}ss preserves upper lanes and sticky flags", f"f3 0f {opcode} c1",
            upper, three, mxcsr=MXCSR_RESET | sticky, approximations=approximations[:1])
        add(f"{op}ss unaligned m32, DAZ on, exceptions unmasked", f"f3 0f {opcode} 00",
            upper, mxcsr=0xE040 | sticky, offset=1,
            data=b"\0" + (sign | 1).to_bytes(4, "little"))
        packed_normals = packed(32, *normals).to_bytes(16, "little")
        add(f"{op}ps aligned m128 and directed rounding", f"0f {opcode} 00",
            upper, data=packed_normals, mxcsr=0x5F80 | sticky, approximations=approximations)
        add(f"{op}ps rejects unaligned m128", f"0f {opcode} 00",
            upper, data=b"\0" + packed_normals, offset=1)
        add(f"{op}ps treats subnormals as signed zeros with DAZ off", f"0f {opcode} c1",
            upper, packed(32, 1, sign | 1, 0, sign), mxcsr=sticky)
        add(f"{op}ps quiets SNaN and handles signed infinities", f"0f {opcode} c0",
            packed(32, qnan, snan, inf, sign | inf), mxcsr=sticky)


def add_binary64_cases(add: Callable[..., None]) -> None:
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
    add("cvtsd2si negative r32 zero-extends", "f2 0f 2d c1", b=f64(-2), rax=0xCAFEBABE00200000)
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


def f32(value: float) -> int:
    return int.from_bytes(struct.pack("<f", value), "little")


def f64(value: float) -> int:
    return int.from_bytes(struct.pack("<d", value), "little")


def packed(bits: int, *lanes: int) -> int:
    return sum(value << (bits * i) for i, value in enumerate(lanes))


def add_packed_arithmetic_cases(add: Callable[..., None]) -> None:
    high = 0x123456789ABCDEF01234567800000000
    for rc, mode in enumerate(("nearest", "downward", "upward", "toward zero")):
        csr = MXCSR_RESET | (rc << 13)
        for label, opcode, a, b in (
            ("addss positive tie", "58", f32(1), f32(2**-24)),
            ("subss cancellation", "5c", f32(-1), f32(-1)),
            ("mulss overflow", "59", 0x7F7FFFFF, f32(2)),
            ("mulss negative tiny inexact", "59", 0x80800000, f32(0.5) - 1),
            ("divss recurring fraction", "5e", f32(-1), f32(3)),
            ("sqrtss irrational", "51", 0x7FC00012, f32(2)),
        ):
            add(f"{label} {mode}", f"f3 0f {opcode} c1", high | a, b, mxcsr=csr)

    for label, opcode, a, b, control_bits in (
        ("sqrtss negative zero", "51", 0, 0x80000000, 0),
        ("addss first NaN and second signalling NaN", "58", 0x7FC00012, 0xFF800034, 0),
        ("mulss zero times positive infinity", "59", 0, 0x7F800000, 0),
        ("divss finite by negative infinity", "5e", f32(2), 0xFF800000, 0),
        ("mulss exact subnormal input", "59", 1, f32(2), 0),
        ("mulss DAZ preserves the negative sign", "59", 0x80000001, f32(2), 0x40),
        ("divss denormal by zero", "5e", 1, 0x80000000, 0),
    ):
        add(label, f"f3 0f {opcode} c1", high | a, b, mxcsr=MXCSR_RESET | control_bits)
    add_arithmetic_nan_cases(add, "ss", 32, f32, "f3", high)
    add_binary32_ftz_cases(add, high)
    add_scalar_daz_cases(add, high)
    add("addss reads unaligned m32", "f3 0f 58 00", high | f32(1),
        data=bytes(1) + f32(2).to_bytes(4, "little"), offset=1)

    for suffix, bits, encode, packed_prefix, horizontal_prefix, round_opcode in (
        ("ps", 32, f32, "", "f2", "08"), ("pd", 64, f64, "66", "66", "09"),
    ):
        count = 128 // bits
        left = packed(bits, *(encode(i) for i in (1, 3, 7, 12)[:count]))
        right = packed(bits, *(encode(i) for i in (6, 12, 17, 25)[:count]))
        for opname, opcode in (("add", "58"), ("sub", "5c"), ("mul", "59"), ("div", "5e"), ("sqrt", "51")):
            add(f"{opname}{suffix} distinct register lanes", f"{packed_prefix} 0f {opcode} c1", left, right)
        for opname, opcode in (("addsub", "d0"), ("hadd", "7c"), ("hsub", "7d")):
            add(f"{opname}{suffix} lane order", f"{horizontal_prefix} 0f {opcode} c1", left, right)
        add_packed_operand_cases(add, suffix, bits, encode, packed_prefix, horizontal_prefix)
        add_arithmetic_nan_cases(add, suffix, bits, encode, packed_prefix)
        add(f"mul{suffix} misaligned m128 faults", f"{packed_prefix} 0f 59 00",
            left, data=bytes(17), offset=1)
        add(f"div{suffix} combines lane exceptions", f"{packed_prefix} 0f 5e c1",
            packed(bits, 0, encode(1)), 0)
        dot_opcode = "40" if bits == 32 else "41"
        add(f"dp{suffix} non-adjacent input and output masks", f"66 0f 3a {dot_opcode} c1 53", left, right)
        add(f"dp{suffix} excludes masked NaNs", f"66 0f 3a {dot_opcode} c1 11", left,
            packed(bits, encode(1), encode(float("nan"))))
        add(f"round{suffix} preserves negative zero", f"66 0f 3a {round_opcode} c1 00", left,
            packed(bits, encode(-0.25), encode(2.5)))
        add(f"round{suffix} sets IE even with PE suppressed", f"66 0f 3a {round_opcode} c1 0b", left,
            packed(bits, encode(-1.25), encode(float("inf")) | 1))
        for control, bits_set in (("DAZ off", 0), ("DAZ on", 0x40)):
            add(f"round{suffix} subnormal with {control}", f"66 0f 3a {round_opcode} c1 02",
                left, packed(bits, 1, (1 << (bits - 1)) | 1), mxcsr=MXCSR_RESET | bits_set)

    add_dot_product_cases(add)

    for opcode, encode, suffix in (("0a", f32, "ss"), ("0b", f64, "sd")):
        for label, imm, control in (
            ("raises PE and no DE", "02", 0),
            ("suppresses PE", "0a", 0),
            ("applies DAZ", "02", 0x40),
            ("uses MXCSR RC", "04", 0x4000),
        ):
            add(f"round{suffix} {label}", f"66 0f 3a {opcode} c1 {imm}", high, 1,
                mxcsr=MXCSR_RESET | control)
        add(f"round{suffix} negative zero", f"66 0f 3a {opcode} c1 03", high, encode(-0.25))


def add_dot_product_cases(add: Callable[..., None]) -> None:
    add("dpps pairwise sum loses two half ulps", "66 0f 3a 40 c1 f1",
        packed(32, f32(2**25), f32(1), f32(-(2**25)), f32(1)), packed(32, *([f32(1)] * 4)))
    for suffix, bits, encode, opcode in (("ps", 32, f32, "40"), ("pd", 64, f64, "41")):
        one_up = encode(1) + 1
        add(f"dp{suffix} raises PE from a product with an exact reduction",
            f"66 0f 3a {opcode} c1 11", one_up, one_up)
        add(f"dp{suffix} raises OE and PE from a product", f"66 0f 3a {opcode} c1 11",
            encode(float("inf")) - 1, encode(2))
        min_normal = encode(2 ** (-126 if bits == 32 else -1022))
        for control, bits_set in (("DAZ off", 0), ("DAZ on", 0x40)):
            add(f"dp{suffix} denormal multiplicand with {control}", f"66 0f 3a {opcode} c1 11",
                1, encode(2), mxcsr=MXCSR_RESET | bits_set)
            add(f"dp{suffix} denormal product from normal sources with {control}",
                f"66 0f 3a {opcode} c1 11", min_normal, encode(0.5), mxcsr=MXCSR_RESET | bits_set)
    for mode, control_bits in (("nearest", 0), ("upward", 0x4000)):
        add(f"dppd rounds the sum of two selected products {mode}", "66 0f 3a 41 c1 33",
            packed(64, f64(1), f64(2**-53)), packed(64, f64(1), f64(1)),
            mxcsr=MXCSR_RESET | control_bits)


def add_binary32_ftz_cases(add: Callable[..., None], high: int) -> None:
    minimum_normal = 1 << 23
    negative_minimum_normal = (1 << 31) | minimum_normal
    for near_half, exactness in ((f32(0.5), "exact"), (f32(0.5) - 1, "inexact")):
        for control_bits, control in ((0, "gradual underflow"), (0x8000, "FTZ")):
            add(f"mulss {exactness} negative tiny with {control}", "f3 0f 59 c1",
                high | negative_minimum_normal, near_half, mxcsr=MXCSR_RESET | control_bits)
    for mode, control_bits in (("upward", 0xC000), ("downward", 0xA000)):
        add(f"mulss FTZ near minimum normal {mode}", "f3 0f 59 c1",
            high | (minimum_normal + 1), f32(1) - 2, mxcsr=MXCSR_RESET | control_bits)


def add_scalar_daz_cases(add: Callable[..., None], high: int) -> None:
    for op, opcode in (("add", "58"), ("sub", "5c"), ("sqrt", "51")):
        for control, bits_set in (("DAZ off", 0), ("DAZ on", 0x40)):
            add(f"{op}ss subnormal with {control}", f"f3 0f {opcode} c1", high, 1,
                mxcsr=MXCSR_RESET | bits_set)


def add_arithmetic_nan_cases(add: Callable[..., None], suffix: str, bits: int,
                             encode: Callable[[float], int], prefix: str, high: int = 0) -> None:
    sign = 1 << (bits - 1)
    one = encode(1)
    for kind, nan in (("QNaN", encode(float("nan")) | 0x1234),
                      ("SNaN", encode(float("inf")) | 0x5678)):
        for op, opcode in (("add", "58"), ("sub", "5c"), ("mul", "59"), ("div", "5e")):
            code = f"{prefix} 0f {opcode} c1"
            if suffix == "ss":
                add(f"{op}{suffix} {kind} destination", code, high | nan, one)
                add(f"{op}{suffix} negative {kind} source", code, high | one, sign | nan)
            else:
                add(f"{op}{suffix} {kind} in opposite operands", code,
                    packed(bits, nan, one), packed(bits, one, sign | nan))
        src = sign | nan if suffix == "ss" else packed(bits, encode(4), sign | nan)
        add(f"sqrt{suffix} negative {kind} source", f"{prefix} 0f 51 c1", high, src)


def add_packed_operand_cases(add: Callable[..., None], suffix: str, bits: int,
                             encode: Callable[[float], int], prefix: str,
                             horizontal_prefix: str) -> None:
    sign = 1 << (bits - 1)
    inf = encode(float("inf"))
    qnan, snan = encode(float("nan")) | 0x1234, sign | inf | 0x5678
    for op, opcode in (("add", "58"), ("sub", "5c"), ("mul", "59"), ("div", "5e"), ("sqrt", "51")):
        for label, control_bits in (("with DE", 0), ("with DAZ", 0x40)):
            add(f"{op}{suffix} subnormal and infinite sources {label}", f"{prefix} 0f {opcode} c1",
                packed(bits, encode(2), sign), packed(bits, 1, inf), mxcsr=MXCSR_RESET | control_bits)
    add(f"add{suffix} NaN priority in both operand positions", f"{prefix} 0f 58 c1",
        packed(bits, qnan, encode(1)), packed(bits, snan, sign | qnan))
    minimum_normal = encode(2 ** (-126 if bits == 32 else -1022))
    half = encode(0.5)
    add(f"mul{suffix} flushes exact and inexact tiny lanes", f"{prefix} 0f 59 c1",
        packed(bits, sign | minimum_normal, minimum_normal),
        packed(bits, half - 1, half), mxcsr=MXCSR_RESET | 0x8000)
    add(f"addsub{suffix} quiets the first NaN in each lane", f"{horizontal_prefix} 0f d0 c1",
        packed(bits, qnan, snan), packed(bits, snan, qnan))
    for op, opcode in (("addsub", "d0"), ("hadd", "7c"), ("hsub", "7d")):
        for label, control_bits in (("with DE", 0), ("with DAZ", 0x40)):
            add(f"{op}{suffix} denormal and infinite sources {label}", f"{horizontal_prefix} 0f {opcode} c1",
                packed(bits, sign | 1, sign), packed(bits, inf, encode(1)), mxcsr=MXCSR_RESET | control_bits)
        for kind, nan in (("QNaN", qnan), ("SNaN", snan)):
            add(f"{op}{suffix} only {kind} sources", f"{horizontal_prefix} 0f {opcode} c1",
                packed(bits, nan, encode(2)), packed(bits, encode(1), nan ^ sign))
    for op, opcode in (("hadd", "7c"), ("hsub", "7d")):
        add(f"{op}{suffix} picks the low-lane NaN", f"{horizontal_prefix} 0f {opcode} c1",
            packed(bits, qnan, snan), packed(bits, snan, qnan))


def add_conversion_cases(add: Callable[..., None]) -> None:
    upper = 0x123456789ABCDEF0123456789ABCDEF0
    add("cvtsi2ss signed r32", "f3 0f 2a c1", upper, rcx=0x80000000)
    add("cvtsi2ss rounds inexact r64 upward", "f3 48 0f 2a c1", upper,
        rcx=(1 << 24) + 1, mxcsr=MXCSR_RESET | 0x4000)
    add("cvtss2si signed r32 zero-extends", "f3 0f 2d c1", b=f32(-2.5), rax=0xCAFEBABE00200000)
    add("cvttss2si signed r64 truncates", "f3 48 0f 2c c1", b=f32(-1.75), mxcsr=MXCSR_RESET | 0x2000)
    add_conversion_integer_limits(add)
    add_conversion_daz_cases(add, upper)
    add("cvtdq2ps uses all signed dwords", "0f 5b c1", upper,
        packed(32, 1, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFF))
    for label, prefix in (("rounds by RC", "66"), ("truncates irrespective of RC", "f3")):
        add(f"cvtps2dq {label} and combines IE and PE", f"{prefix} 0f 5b c1", upper,
            packed(32, f32(1.75), f32(-1.75), f32(1 << 31), f32(-(1 << 31))),
            mxcsr=MXCSR_RESET | 0x4000)
    add("cvtps2pd takes two low lanes from unaligned m64", "0f 5a 00", upper,
        data=bytes(1) + packed(32, 0x80000001, f32(3.5)).to_bytes(8, "little"), offset=1)
    add("cvtps2pd reads m64 at page end", "0f 5a 00", upper, offset=0x1000 - 8)
    add("cvtss2sd widens and quiets signalling NaN", "f3 0f 5a c1", upper, 0xFF801234)
    add("cvtpd2ps clears high half", "66 0f 5a c1", upper,
        packed(64, f64(2.5), 0xFFF00000C0000000))
    add("cvtpd2ps aligned source exact tiny with FTZ", "66 0f 5a 00", upper,
        data=packed(64, f64(2**-149), f64(-2**-149)).to_bytes(16, "little"),
        mxcsr=MXCSR_RESET | 0x8000)
    add("cvtsd2ss preserves a tiny negative sign", "f2 0f 5a c1", upper, f64(-2**-151))
    add("cvtsd2ss directed overflow", "f2 0f 5a c1", upper, f64(2**128),
        mxcsr=MXCSR_RESET | 0x6000)


def add_conversion_daz_cases(add: Callable[..., None], upper: int) -> None:
    for control, bits_set in (("DAZ off", 0), ("DAZ on", 0x40)):
        csr = MXCSR_RESET | bits_set
        add(f"cvtss2si rounds subnormal upward with {control}", "f3 0f 2d c1", b=1,
            mxcsr=csr | 0x4000)
        add(f"cvttss2si truncates subnormal with {control}", "f3 0f 2c c1", b=1, mxcsr=csr)
        add(f"cvtps2dq rounds subnormals upward with {control}", "66 0f 5b c1", upper,
            packed(32, 1, 0x80000001), mxcsr=csr | 0x4000)
        add(f"cvttps2dq truncates subnormals with {control}", "f3 0f 5b c1", upper,
            packed(32, 1, 0x80000001), mxcsr=csr)
        add(f"cvtps2pd widens subnormals with {control}", "0f 5a c1", upper,
            packed(32, 1, 0x80000001), mxcsr=csr)
        add(f"cvtss2sd widens a negative subnormal with {control}", "f3 0f 5a c1", upper,
            0x80000001, mxcsr=csr)
        add(f"cvtsd2ss narrows a double subnormal with {control}", "f2 0f 5a c1", upper,
            1, mxcsr=csr | 0x4000)
        add(f"cvtpd2ps narrows double subnormals with {control}", "66 0f 5a c1", upper,
            packed(64, 1, 0x8000000000000001), mxcsr=csr | 0x4000)


def add_conversion_integer_limits(add: Callable[..., None]) -> None:
    for op, opcode in (("cvtss2si", "2d"), ("cvttss2si", "2c")):
        for bits, rex in ((32, ""), (64, "48")):
            limit = 1 << (bits - 1)
            code = f"f3 {rex} 0f {opcode} c1"
            add(f"{op} valid int{bits} minimum", code, b=f32(-limit))
            add(f"{op} int{bits} overflow", code, b=f32(limit))
