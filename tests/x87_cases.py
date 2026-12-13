from dataclasses import replace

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
        code = bytes((0xDB, opcode))
        cases.extend([
            ExecCase(f"{name} takes a pending x87 exception", code, regs, 0,
                     expected_fault="x87", x87=pending),
            ExecCase(f"{name} preserves x87 state", code, regs, 0, x87=with_conditions),
        ])
    cases.extend([
        ExecCase("FLD m80 masks stack overflow", fld, regs, 0, data=data,
                 x87=replace(start, tags=0xFF), x87_status_mask=0xBAFF, mxcsr=0x5F80),
        ExecCase("FLD ST(1) masks stack underflow", bytes.fromhex("d9c1"), regs, 0,
                 x87=start, x87_status_mask=0xBAFF, mxcsr=0x5F80),
    ])
    return cases
