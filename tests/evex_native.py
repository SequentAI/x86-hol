#!/usr/bin/env python3
"""Capture full AVX-512 state on x86-64 Linux."""

import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from cases import CpuFeature, ExecCase
from evex_cases import evex_cases, opmask_cases
from native_exec import NativeCapture, NativeCpu, Outcome, Skipped, native_binding, parse_native_outcome, run_native

__all__ = ["EvexReplay", "live_capture", "recorded_replays"]


@dataclass(frozen=True)
class EvexCapture:
    cpu: NativeCpu
    outcomes: list[Outcome | Skipped]

    @classmethod
    def check(cls, cases: list[ExecCase], capture: NativeCapture) -> "EvexCapture":
        outcomes = []
        for case, line in zip(cases, capture.lines, strict=True):
            outcome = parse_native_outcome(line)
            missing = (case.required_features | CpuFeature.FSGSBASE) & ~capture.cpu.available
            if isinstance(outcome, Skipped):
                if not missing or missing != outcome.missing or missing == CpuFeature.FSGSBASE:
                    raise ValueError(f"{case.name}: unexpected feature skip {outcome.missing.name}")
            else:
                if missing or outcome.evex is None:
                    raise ValueError(f"{case.name}: expected a feature skip or full EVEX state")
                stop = case.entry if case.expected_fault else case.entry + len(case.code)
                if outcome.fault != case.expected_fault or outcome.rip != stop:
                    raise ValueError(f"{case.name}: expected {case.expected_fault or 'success'} at {stop:#x}, "
                                     f"got {outcome.fault or 'success'} at {outcome.rip:#x}")
                if not case.evex_project_fault and outcome.x87_pointers != (0, 0, 0):
                    raise ValueError(f"{case.name}: x87 opcode or pointers changed")
            outcomes.append(outcome)
        return cls(capture.cpu, outcomes)

    @classmethod
    def read(cls, path: Path, cases: list[ExecCase]) -> "EvexCapture":
        lines = path.read_text().splitlines()
        header = len(NativeCpu.PREFIXES)
        cpu = NativeCpu.parse(lines[:header])
        output = []
        for case, entry in zip(cases, lines[header:], strict=True):
            binding, line = entry.split(" ", maxsplit=1)
            if binding != native_binding(cpu, case, line):
                raise ValueError(f"{path.name}: {case.name}: observation binding differs")
            output.append(line)
        return cls.check(cases, NativeCapture(cpu, tuple(output)))



@dataclass(frozen=True)
class EvexReplay:
    cpu: NativeCpu
    case: ExecCase
    outcome: Outcome

    @property
    def label(self) -> str:
        return f"{self.case.name} ({self.cpu.vendor} {self.cpu.signature:08x})"

    @property
    def project_fault(self) -> bool:
        # Masked stores can partially write, and SIMD faults can set MXCSR flags.
        return self.case.evex_project_fault


def recorded_replays(tests: Path, cases: list[ExecCase]) -> list[EvexReplay]:
    replays = []
    vendors = set()
    for path in sorted((tests / "evex-state-observations").glob("*.txt")):
        capture = EvexCapture.read(path, cases)
        counts = Counter()
        for case, outcome in zip(cases, capture.outcomes, strict=True):
            if isinstance(outcome, Skipped):
                raise ValueError(f"{path.name}: {case.name}: committed observation skipped")
            replays.append(EvexReplay(capture.cpu, case, outcome))
            counts["fault" if outcome.fault else "success"] += 1
        vendors.add(capture.cpu.vendor)
        print(f"{capture.cpu.vendor} {capture.cpu.model}: {counts['success']} successes, {counts['fault']} faults")
    if vendors != {"AuthenticAMD", "GenuineIntel"}:
        raise ValueError(f"expected AMD and Intel AVX-512 recordings, got {sorted(vendors)}")
    return replays

def live_capture(cases: list[ExecCase], cc: str, *, force_unavailable: bool = False,
                 output: Path | None = None) -> EvexCapture:
    raw = run_native(cases, cc, force_evex_unavailable=force_unavailable)
    if output is not None and raw.cpu.available & CpuFeature.AVX512F:
        bound = [f"{native_binding(raw.cpu, case, line)} {line}"
                 for case, line in zip(cases, raw.lines, strict=True)]
        output.write_text("\n".join((*raw.cpu.record, *bound)) + "\n")
    capture = EvexCapture.check(cases, raw)
    skips = Counter(outcome.missing.name for outcome in capture.outcomes if isinstance(outcome, Skipped))
    executed = len(cases) - sum(skips.values())
    if force_unavailable and (executed or capture.cpu.available & CpuFeature.AVX512F):
        raise ValueError("forced-unavailable AVX-512 check enabled live execution")
    if not capture.cpu.available & CpuFeature.AVX512F:
        reason = "forced" if force_unavailable else "requires AVX-512F with XMM/YMM/opmask/ZMM OS state"
        print(f"AVX-512 unavailable ({reason}), executed {executed} cases")
    else:
        print(f"AVX-512 executed {executed} cases")
    for reason, count in sorted(skips.items()):
        print(f"AVX-512 skipped {count} cases missing {reason}")
    return capture


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--force-unavailable", action="store_true")
    mode.add_argument("--record-native", type=Path, metavar="FILE")
    args = parser.parse_args()
    cases = evex_cases() + opmask_cases()
    live_capture(cases, args.cc, force_unavailable=args.force_unavailable, output=args.record_native)


if __name__ == "__main__":
    main()
