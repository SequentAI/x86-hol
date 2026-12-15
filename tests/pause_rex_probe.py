#!/usr/bin/env python3
"""Record whether F3 + REX.B + 90 preserves or exchanges RAX and R8."""

from cases import RAX, RSP, STACK_TOP, ExecCase
from generate_exec import run_native

R8 = 8


def main() -> None:
    regs = [0] * 16
    regs[RSP] = STACK_TOP
    regs[RAX], regs[R8] = 0x123456789ABCDEF0, 0xFEDCBA9876543210
    cases = [ExecCase(code, bytes.fromhex(code), regs, flags=0)
             for code in ("f390", "664190", "4190", "4990", "f34190",
                          "f34990", "66f34190", "f3664190")]
    print(f"Input: RAX={regs[RAX]:016x} R8={regs[R8]:016x}")
    for case, outcome in zip(cases, run_native(cases, "cc")):
        if outcome.fault is not None:
            raise SystemExit(f"{case.name}: {outcome.fault}")
        if outcome.rip != case.entry + len(case.code):
            raise SystemExit(f"{case.name}: stopped at {outcome.rip:#x}")
        print(f"{case.name}: RAX={outcome.regs[RAX]:016x} R8={outcome.regs[R8]:016x}")


if __name__ == "__main__":
    main()
