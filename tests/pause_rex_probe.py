#!/usr/bin/env python3
"""Record whether F3 + REX.B + 90 preserves or exchanges RAX and R8."""

from dataclasses import replace

from cases import RAX, RSP, STACK_TOP, ExecCase
from native_exec import run_native

R8 = 8


def main() -> None:
    regs = [0] * 16
    regs[RSP] = STACK_TOP
    regs[RAX], regs[R8] = 0x123456789ABCDEF0, 0xFEDCBA9876543210
    exchange_controls = {"f34190": "4190", "f34990": "4990",
                         "66f34190": "664190", "f3664190": "664190"}
    encodings = ("f390", "664190", "4190", "4990", *exchange_controls)
    cases = [ExecCase(code, bytes.fromhex(code), regs, flags=0) for code in encodings]
    print(f"Input: RAX={regs[RAX]:016x} R8={regs[R8]:016x}")
    effects = {}
    outcomes = run_native(cases, "cc").require_outcomes(cases)
    for case, outcome in zip(cases, outcomes, strict=True):
        if outcome.fault is not None:
            raise SystemExit(f"{case.name}: {outcome.fault}")
        if outcome.rip != case.entry + len(case.code):
            raise SystemExit(f"{case.name}: stopped at {outcome.rip:#x}")
        print(f"{case.name}: RAX={outcome.regs[RAX]:016x} R8={outcome.regs[R8]:016x}")
        effects[case.name] = replace(outcome, rip=0)

    prefixed = [effects[code] for code in exchange_controls]
    if prefixed == [effects["f390"]] * len(prefixed):
        print("F3 REX.B 90 matches the PAUSE profile")
    elif prefixed == [effects[code] for code in exchange_controls.values()]:
        print("F3 REX.B 90 matches the exchange profile")
    else:
        raise SystemExit("F3 REX.B 90 results match neither modeled CPU profile")


if __name__ == "__main__":
    main()
