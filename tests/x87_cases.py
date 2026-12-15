from dataclasses import replace
import struct

from cases import DATA_BASE, RAX, RDI, RSP, STACK_TOP, ExecCase, X87State

__all__ = ["x87_cases"]


def x87_cases() -> list[ExecCase]:
    regs = [0] * 16
    regs[RAX] = 0x0123456789ABCDEF
    regs[RSP] = STACK_TOP
    regs[RDI] = DATA_BASE
    physical = tuple(0x3FFF8000000000000000 + (r << 56) for r in range(8))
    start = X87State(physical, fsw=3 << 11, tags=1 << 3)
    with_conditions = replace(start, fsw=start.fsw | 0x4700)
    masked = replace(start, fsw=start.fsw | 0x0004)
    pending = replace(masked, fcw=0x037B, fsw=masked.fsw | 0x8080)
    value = 0xC0009000000000000000
    data = value.to_bytes(10, "little")
    fld = bytes.fromhex("db2f")  # fld tbyte ptr [rdi]
    movq = bytes.fromhex("480f6ef0")  # movq mm6, rax
    emms = bytes.fromhex("0f77")
    fwait = bytes.fromhex("9b")
    cases = [
        ExecCase("FLD m80 pushes at nonzero TOP", fld, regs, 0, data=data,
                 x87=start, x87_status_mask=0xBAFF),
        ExecCase("FLD m80 then MOVQ aliases the physical register file", fld + movq,
                 regs, 0, data=data, single=False, x87=start, x87_status_mask=0xBAFF),
        ExecCase("FLD m80 then MOVQ and EMMS clear the tags", fld + movq + emms,
                 regs, 0, data=data, single=False, x87=start, x87_status_mask=0xBAFF),
        ExecCase("FWAIT takes a pending x87 exception", fwait, regs, 0,
                 expected_fault="x87", x87=pending),
        ExecCase("EMMS takes a pending x87 exception", emms, regs, 0,
                 expected_fault="x87", x87=pending),
        ExecCase("FLDCW unmasks a sticky x87 exception", bytes.fromhex("d92f"), regs, 0,
                 data=pending.fcw.to_bytes(2, "little"), x87=masked, x87_status_mask=0xB8FF),
        ExecCase("EMMS clears TOP and tags", emms, regs, 0, x87=start),
        ExecCase("FWAIT succeeds without a pending exception", fwait, regs, 0,
                 x87=with_conditions, x87_status_mask=0xB8FF),
    ]
    for name, opcode in (("FNENI", 0xE0), ("FNDISI", 0xE1), ("FNSETPM", 0xE4)):
        cases.append(ExecCase(f"{name} preserves x87 state", bytes((0xDB, opcode)),
                              regs, 0, x87=with_conditions))
    cases.extend([
        ExecCase("FLD m80 masks stack overflow", fld, regs, 0, data=data,
                 x87=replace(start, tags=0xFF), x87_status_mask=0xBAFF, mxcsr=0x5F80),
        ExecCase("FLD ST(1) masks stack underflow", bytes.fromhex("d9c1"), regs, 0,
                 x87=start, x87_status_mask=0xBAFF, mxcsr=0x5F80),
    ])
    exact = _ExactCases(regs)
    exact.add_compares()
    exact.add_memory()
    exact.add_arithmetic()
    return cases + _arithmetic_cases(regs) + exact.cases


def _arithmetic_cases(regs: list[int]) -> list[ExecCase]:
    sign_bit, one, two = _SIGN, _ONE, _TWO
    minimum = 0x00018000000000000000
    start = replace(_EXACT_START, st=(0, 0, 0, _THREE, two, 0, 0, 0))
    builder = _ExactCases(regs)
    cases = builder.cases
    add = builder.add_bytes

    for ext, name in ((0, "FADD"), (1, "FMUL"), (4, "FSUB"), (5, "FSUBR"),
                      (6, "FDIV"), (7, "FDIVR")):
        add(f"{name} ST(0), ST(1)", bytes((0xD8, 0xC1 | ext << 3)))
        reverse = ext ^ 1 if ext >= 4 else ext
        add(f"{name} ST(1), ST(0)", bytes((0xDC, 0xC1 | reverse << 3)))
        add(f"{name}P ST(1), ST(0)", bytes((0xDE, 0xC1 | reverse << 3)))
        add(f"{name} m32", bytes((0xD8, 0x07 | ext << 3)), data=struct.pack("<f", 2.5))
        add(f"{name} m64", bytes((0xDC, 0x07 | ext << 3)), data=struct.pack("<d", 2.5))
    fsqrt = bytes.fromhex("d9fa")
    add("FSQRT ST(0)", fsqrt, two)

    fadd = bytes.fromhex("d8c1")
    fmul = bytes.fromhex("d8c9")
    fdiv = bytes.fromhex("d8f1")
    for pc, bits in ((0, 24), (2, 53), (3, 64)):
        three_quarters_ulp = (one - (bits << 64)) | (1 << 62)
        for rc, rounding in enumerate(("nearest", "down", "up", "zero")):
            fcw = 0x007F | pc << 8 | rc << 10
            add(f"FADD PC{bits} rounds a positive sum {rounding}", fadd,
                one, three_quarters_ulp, fcw=fcw)
            add(f"FADD PC{bits} rounds a negative sum {rounding}", fadd,
                one | sign_bit, three_quarters_ulp | sign_bit, fcw=fcw)
    half_ulp53 = one - (53 << 64)
    add("FADD PC53 rounds the halfway sum to even", fadd, one, half_ulp53, fcw=0x027F)
    add("FADD PC64 preserves the PC53 halfway addend", fadd, one, half_ulp53)
    add("FMUL PC53 tiny fraction rounds on the subnormal grid", fmul, minimum,
        0x3FFE8000000000000600, fcw=0x027F)
    add("FMUL PC53 rounds a tiny result in one step", fmul, minimum,
        0x3FFD8000000000001001, fcw=0x027F)
    add("FMUL PC53 tiny result rounds to minimum normal", fmul, minimum,
        0x3FFEFFFFFFFFFFFFFC00, fcw=0x027F)
    add("FMUL overflows with masked overflow", fmul, 0x7FFEFFFFFFFFFFFFFFFF, two)
    add("FADD normalises a pseudo-denormal", fadd, 0x00008000000000000000, 0)
    add("FADD masks an unnormal operand", fadd, 0x3FFF0000000000000001, one)
    add("FADD masks a pseudo-infinity operand", fadd, 0x7FFF0000000000000000, one)
    add("FADD masks a pseudo-NaN operand", fadd, 0x7FFF4000000000000000, one)
    quiet_nan = 0x7FFFC000000000000015
    signalling_nan = 0x7FFF800000000000003F
    add("FADD propagates the larger quiet NaN payload", fadd, quiet_nan,
        0xFFFFC00000000000002A)
    add("FADD selects the positive NaN on a payload tie", fadd, quiet_nan, quiet_nan | sign_bit)
    add("FADD propagates quiet NaN with a signalling NaN", fadd, signalling_nan, quiet_nan)
    add("FSQRT quiets a signalling NaN", fsqrt, signalling_nan)
    add("FADD masks stack underflow", fadd, one, two, tags=0x08)
    add("FADD widens a binary32 denormal operand", bytes.fromhex("d807"), 0,
        data=(1).to_bytes(4, "little"))
    add("FDIV masks division by zero", fdiv, one, 0x80000000000000000000)
    add("FSQRT masks an invalid negative input", fsqrt, one | sign_bit)
    add("FADD completes with divide-by-zero unmasked", fadd, one, one, fcw=0x037B)
    add("FDIV raises unmasked divide-by-zero before FWAIT", fdiv, one, 0, fcw=0x037B, fault=4)
    add("FMUL raises unmasked exact underflow before FWAIT", fmul, minimum,
        0x3FFE8000000000000000, fcw=0x036F, fault=16)
    add("FADD raises unmasked precision before FWAIT", fadd, one, half_ulp53,
        fcw=0x025F, fault=32)
    add("FADD selects the positive NaN on a reversed payload tie", fadd,
        quiet_nan | sign_bit, quiet_nan)
    pending = replace(start, fcw=0x037B, fsw=start.fsw | 0x8084)
    for name, code, data in (
        ("FADD ST(0), ST(1)", fadd, b""),
        ("FADD m32", bytes.fromhex("d807"), struct.pack("<f", 2.5)),
        ("FSQRT", fsqrt, b""),
    ):
        cases.append(ExecCase(f"{name} takes a pending x87 exception", code, regs, 0,
                              data=data, expected_fault="x87", x87=pending))
    add("FADD quiets a signalling NaN in ST(0)", fadd, signalling_nan, one)
    add("FADD quiets a signalling NaN in ST(1)", fadd, one, signalling_nan)
    return cases


_SIGN = 1 << 79
_ZERO = 0
_ONE = 0x3FFF8000000000000000
_TWO = 0x40008000000000000000
_THREE = 0x4000C000000000000000
_THREE_HALVES = 0x3FFFC000000000000000
_INFINITY = 0x7FFF8000000000000000
_QUIET_NAN = 0x7FFFC000000000000012
_SIGNALLING_NAN = 0x7FFF8000000000000012
_EXACT_START = X87State(fsw=3 << 11, tags=0x18)


class _ExactCases:
    def __init__(self, regs: list[int]) -> None:
        self.regs = regs
        self.cases: list[ExecCase] = []

    def _add(self, name: str, encoding: str, a: int = _THREE, b: int = _TWO, *,
             fcw: int = 0x037F, fsw: int = _EXACT_START.fsw, tags: int = 0x18,
             data: bytes = b"", flags: int = 0, mask: int = 0xBAFF, raised: int = 0) -> None:
        self.add_bytes(name, bytes.fromhex(encoding), a, b, fcw=fcw, fsw=fsw, tags=tags,
                       data=data, flags=flags, mask=mask, fault=raised)

    def add_bytes(self, name: str, code: bytes, a: int = _THREE, b: int = _TWO, *,
                  fcw: int = 0x037F, fsw: int = _EXACT_START.fsw, tags: int = 0x18,
                  data: bytes = b"", flags: int = 0, mask: int = 0xBAFF, fault: int = 0) -> None:
        state = X87State(st=(0, 0, 0, a, b, 0, 0, 0), fcw=fcw, fsw=fsw, tags=tags)
        self.cases.append(ExecCase(
            name, code + (b"\x9b" if fault else b""), self.regs, flags, data=data,
            single=not fault, x87=state, expected_fault="x87" if fault else None,
            x87_status_mask=mask, x87_fault_flag=fault,
        ))

    def add_compares(self) -> None:
        for name, encoding in (
            ("FCOM", "d8d1"), ("FCOMP", "d8d9"), ("FCOMPP", "ded9"),
            ("FCOM DCD1", "dcd1"), ("FCOMP DCD9", "dcd9"), ("FCOMP DED1", "ded1"),
            ("FUCOM", "dde1"), ("FUCOMP", "dde9"), ("FUCOMPP", "dae9"),
        ):
            self._add(name, encoding, _TWO, _THREE, mask=0xFFFF)
        for name, encoding in (("FCOMI", "dbf1"), ("FCOMIP", "dff1"),
                               ("FUCOMI", "dbe9"), ("FUCOMIP", "dfe9")):
            self._add(name, encoding, _ONE, _TWO, flags=0x8D4, fsw=_EXACT_START.fsw | 0x4500, mask=0xFFFF)
        self._add("FCOM marks a quiet NaN invalid", "d8d1", _QUIET_NAN, mask=0xFFFF)
        self._add("FUCOM accepts a quiet NaN", "dde1", _QUIET_NAN, mask=0xFFFF)
        self._add("FUCOM marks a signalling NaN invalid", "dde1", _SIGNALLING_NAN, mask=0xFFFF)
        self._add("FUCOMIP compares after an instruction set C1", "dfe9", _ONE, _TWO,
            fsw=_EXACT_START.fsw | 0x0200, mask=0xFFFF)
        self._add("FCOMIP masks stack underflow and pops", "dff1", fsw=_EXACT_START.fsw | 0x0200,
            tags=0x08, mask=0xFFFF)
        self._add("FCOM raises unmasked invalid", "d8d1", _QUIET_NAN, fcw=0x037E, raised=1)
        self._add("FUCOMI raises unmasked stack underflow", "dbe9", tags=0x08, fcw=0x037E, raised=1)
        self._add("FCOMI masks a denormal operand", "dbf1", 1,
            fsw=_EXACT_START.fsw | 0x0200, mask=0xFFFF)
        self._add("FUCOMIP raises unmasked denormal before FWAIT", "dfe9", 1,
            fcw=0x037D, fsw=_EXACT_START.fsw | 0x0200, mask=0xFFFF, raised=2)
        self._add("FCOMIP marks a quiet NaN invalid before considering denormal", "dff1", _QUIET_NAN, 1,
            fcw=0x037D, fsw=_EXACT_START.fsw | 0x0200, mask=0xFFFF)
        self._add("FUCOMIP ignores a denormal operand when compared with a quiet NaN", "dfe9", 1, _QUIET_NAN,
            fcw=0x037D, fsw=_EXACT_START.fsw | 0x0200, mask=0xFFFF)
        self._add("FTST compares negative zero equal to zero", "d9e4", _SIGN, mask=0xFFFF)
        self._add("FTST raises masked denormal on a subnormal operand", "d9e4", 1, mask=0xFFFF)
        for name, value, tags in (
            ("unsupported", 0x3FFF0000000000000001, 0x18), ("NaN", _QUIET_NAN, 0x18),
            ("normal", _ONE, 0x18), ("infinity", _INFINITY, 0x18), ("zero", _ZERO, 0x18),
            ("empty", _SIGN | _ONE, 0x10), ("subnormal", _SIGN | 1, 0x18),
        ):
            self._add(f"FXAM classifies {name}", "d9e5", value, tags=tags, mask=0xFFFF)

        for suffix, op, modrm, set_flags in (
            ("B", "da", "c1", 1), ("E", "da", "c9", 0x40), ("BE", "da", "d1", 1),
            ("U", "da", "d9", 4), ("NB", "db", "c1", 0), ("NE", "db", "c9", 0),
            ("NBE", "db", "d1", 0), ("NU", "db", "d9", 0),
        ):
            self._add(f"FCMOV{suffix} moves when true", op + modrm, flags=set_flags, mask=0xB8FF)
        self._add("FCMOVNE leaves the destination when false", "dbc9", flags=0x40, mask=0xB8FF)
        self._add("FCMOVB masks empty source even when the move condition is false", "dac1", tags=0x08)
        self._add("FCHS flips a signalling NaN without quieting it", "d9e0", _SIGNALLING_NAN)
        self._add("FABS clears the sign of negative zero", "d9e1", _SIGN)
        self._add("FABS masks stack underflow", "d9e1", tags=0x10)

    def add_memory(self) -> None:
        for ext, name in enumerate(("FIADD", "FIMUL", "FICOM", "FICOMP", "FISUB",
                                    "FISUBR", "FIDIV", "FIDIVR")):
            for op, width, integer, extended in (
                (0xDE, 2, 2, _TWO), (0xDA, 4, 0x30000, 0x4010C000000000000000),
            ):
                if name == "FICOM":
                    lhs, cc, mask = _ONE if width == 2 else _THREE, 0x4400, 0xFFFF
                elif name == "FICOMP":
                    lhs, cc, mask = extended, 0x0500, 0xFFFF
                else:
                    lhs, cc, mask = _THREE, 0, 0xBAFF
                self._add(f"{name} m{8 * width}", f"{op:02x}{7 + 8 * ext:02x}", lhs,
                    data=integer.to_bytes(width, "little", signed=True),
                    fsw=_EXACT_START.fsw | cc, mask=mask)
        for op, width in ((0xDF, 2), (0xDB, 4)):
            integer = -1 if width == 2 else -0x30000
            self._add(f"FILD m{8 * width}", f"{op:02x}07", data=integer.to_bytes(width, "little", signed=True))
            for ext, name in ((1, "FISTTP"), (2, "FIST"), (3, "FISTP")):
                self._add(f"{name} m{8 * width}", f"{op:02x}{7 + 8 * ext:02x}", _THREE_HALVES,
                    data=b"\xa5" * width)
        for modrm, name in (("2f", "FILD"), ("3f", "FISTP")):
            self._add(f"{name} m64", "df" + modrm, _THREE_HALVES, data=(-1 << 63).to_bytes(8, "little", signed=True))
        self._add("FISTTP m64 ignores upward rounding", "dd0f", _THREE_HALVES,
            fcw=0x0B7F, data=b"\xa5" * 8)
        self._add("FISTP stores integer indefinite on overflow", "df1f", 0x400E8000000000000000, data=bytes(2))
        self._add("FISTP raises unmasked invalid before FWAIT", "df1f", _INFINITY, fcw=0x037E,
            data=b"\x55\x55", raised=1)

        for op, width, fmt in ((0xD9, 4, "<f"), (0xDD, 8, "<d")):
            self._add(f"FCOM m{8 * width}", f"{op - 1:02x}17", data=struct.pack(fmt, 3), mask=0xFFFF)
            self._add(f"FCOMP m{8 * width}", f"{op - 1:02x}1f", data=struct.pack(fmt, 4), mask=0xFFFF)
            self._add(f"FLD m{8 * width} widens exactly at PC24", f"{op:02x}07", fcw=0x007F,
                data=struct.pack(fmt, 1.0000001192092896 if width == 4 else 1.0000000000000002))
            self._add(f"FST m{8 * width} honors upward rounding", f"{op:02x}17", _ONE + 1,
                fcw=0x0B7F, data=bytes(width))
            self._add(f"FSTP m{8 * width} preserves the sign of zero", f"{op:02x}1f", _SIGN, data=bytes(width))
        self._add("FLD m32 loads a masked denormal", "d907", data=b"\x01\x00\x00\x00")
        self._add("FLD m64 quiets a signalling NaN", "dd07", data=struct.pack("<Q", 0x7FF0000000000001))
        self._add("FSTP m32 masks overflow", "d91f", 0x7FFEFFFFFFFFFFFFFFFF, data=bytes(4))
        self._add("FSTP m32 masks tiny inexact underflow", "d91f", 1, data=bytes(4))
        self._add("FSTP m32 masks stack underflow", "d91f", tags=0x10, data=bytes(4))

    def add_arithmetic(self) -> None:
        for ext, name in enumerate(("FLD1", "FLDL2T", "FLDL2E", "FLDPI", "FLDLG2", "FLDLN2", "FLDZ")):
            for rc in range(4) if 1 <= ext <= 5 else (0,):
                self._add(f"{name} with RC={rc}", f"d9{0xE8 + ext:02x}", fcw=0x007F | rc << 10)
        self._add("FLDPI masks stack overflow", "d9eb", tags=0xFF)
        self._add("FRNDINT ties to even at reduced PC", "d9fc", _THREE_HALVES, fcw=0x007F)
        self._add("FRNDINT produces negative zero toward zero", "d9fc", _SIGN | (_ONE - (1 << 64)), fcw=0x0F7F)
        self._add("FRNDINT raises unmasked precision", "d9fc", _THREE_HALVES, fcw=0x035F, raised=32)
        self._add("FSCALE ignores precision control and truncates a negative exponent", "d9fd",
            _ONE + 1, _SIGN | _THREE_HALVES, fcw=0x007F)
        self._add("FSCALE normalizes a masked subnormal", "d9fd", 1, 0x4005FC00000000000000)
        self._add("FXTRACT makes the significand the new top", "d9f4", _SIGN | _THREE)
        self._add("FXTRACT masks stack underflow", "d9f4", tags=0x10)
        self._add("FXTRACT masks stack underflow with occupied ST(7)", "d9f4", tags=0x14)
        self._add("FXTRACT masks stack overflow", "d9f4", tags=0xFF)
        self._add("FXTRACT on negative zero masks division by zero", "d9f4", _SIGN)
        self._add("FXTRACT raises unmasked divide-by-zero", "d9f4", _ZERO, fcw=0x037B, raised=4)
        self._add("FPREM truncates the quotient and clears C2", "d9f8", 0x4002B800000000000000, _TWO,
            fsw=_EXACT_START.fsw | 0x0400, mask=0xFFFF)
        self._add("FPREM1 rounds a quotient halfway to even", "d9f5", 0x4001A000000000000000, _TWO, mask=0xFFFF)
        self._add("FPREM1 handles a negative dividend", "d9f5", _SIGN | _THREE, _TWO, mask=0xFFFF)
        self._add("FPREM completes at exponent gap 63", "d9f8", _ONE + (63 << 64), _ONE, mask=0xFFFF)
        self._add("FPREM masks invalid for a zero divisor", "d9f8", b=_ZERO, mask=0xB8FF)
        self._add("FPREM raises unmasked invalid for a zero divisor", "d9f8", b=_ZERO, fcw=0x037E, raised=1)
        self.cases.append(ExecCase(
            "FWAIT traps after FLDCW unmasks a sticky exception", bytes.fromhex("d92f9b"),
            self.regs, 0, data=bytes.fromhex("7b03"), single=False, expected_fault="x87",
            x87=replace(_EXACT_START, fsw=_EXACT_START.fsw | 4), x87_status_mask=0xB8FF,
        ))
