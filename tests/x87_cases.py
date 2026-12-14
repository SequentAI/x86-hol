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
    return cases + _arithmetic_cases(regs)


def _arithmetic_cases(regs: list[int]) -> list[ExecCase]:
    sign_bit = 1 << 79
    one = 0x3FFF8000000000000000
    two = 0x40008000000000000000
    three = 0x4000C000000000000000
    minimum = 0x00018000000000000000
    start = X87State((0, 0, 0, three, two, 0, 0, 0), fsw=3 << 11, tags=0x18)
    cases: list[ExecCase] = []

    def add(name: str, code: bytes, a: int = three, b: int = two, *,
            fcw: int = 0x037F, tags: int = 0x18, data: bytes = b"", fault: int = 0) -> None:
        x87 = replace(start, st=(0, 0, 0, a, b, 0, 0, 0), fcw=fcw, tags=tags)
        cases.append(ExecCase(name, code + (b"\x9b" if fault else b""), regs, 0,
                              data=data, expected_fault="x87" if fault else None,
                              single=not fault, x87=x87, x87_status_mask=0xBAFF,
                              x87_fault_flag=fault))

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
