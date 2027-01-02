"""Compare committed x86-hol observations with the pinned Rattle interpreter."""
import argparse
import json
import subprocess
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable, TextIO

from rattle_convert import Case, cases, replay_ids

# The HOL fault type collapses these invalid encodings to Unsupported.
DECODE_REJECTIONS = {
    "exec_case_5139": "lock addq to a register",
    "avx_case_75": "vaesimc with a non-reserved vvvv faults",
    "avx_case_76": "vaesimc with L set faults",
    "avx_case_77": "vblendvpd with W set faults",
    "avx_case_78": "vmovss memory store with a non-reserved vvvv faults",
    "avx_case_79": "vpsllw immediate with a memory source faults",
}

SIMD_FAULT = "HOL has no successor state on a fault; Rattle reports the raised MXCSR flag."
X87_FAULT = "HOL faults at the arithmetic instruction; Rattle reports the exception at FWAIT."


def check_words(name: str, values: list[int], bits: int, count: int | None = None) -> None:
    if type(values) is not list or (count is not None and len(values) != count):
        raise ValueError(f"invalid Rattle {name} array")
    if any(type(value) is not int or not 0 <= value < 1 << bits for value in values):
        raise ValueError(f"invalid Rattle {name} word")


@dataclass(frozen=True)
class Actual:
    id: str
    status: str
    rip: int
    gpr: list[int]
    xmm: list[int]
    ymmh: list[int]
    zmm: list[int]
    masks: list[int]
    fs: int
    gs: int
    flags: int
    mxcsr: int
    st: list[int]
    fcw: int
    fsw: int
    tags: int
    fop: int
    fip: int
    fdp: int
    data: list[int]
    stack: list[int]
    steps: int
    faultAddress: int | None

    def __post_init__(self) -> None:
        if type(self.id) is not str or type(self.status) is not str:
            raise ValueError("invalid Rattle case identity or status")
        check_words("gpr", self.gpr, 64, 16)
        check_words("xmm", self.xmm, 128, 16)
        check_words("ymmh", self.ymmh, 128, 16)
        check_words("zmm", self.zmm, 512, 32)
        check_words("masks", self.masks, 64, 8)
        check_words("st", self.st, 80, 8)
        check_words("data", self.data, 8)
        check_words("stack", self.stack, 8)
        check_words("64-bit fields", [self.rip, self.fs, self.gs, self.flags, self.steps, self.fip, self.fdp], 64)
        check_words("MXCSR", [self.mxcsr], 32)
        check_words("x87 control and status", [self.fcw, self.fsw], 16)
        check_words("x87 tags", [self.tags], 8)
        check_words("x87 opcode", [self.fop], 11)
        if self.faultAddress is not None:
            check_words("fault address", [self.faultAddress], 64)


@dataclass(frozen=True)
class Difference:
    field: str
    hol: str | int
    rattle: str | int


@dataclass(frozen=True)
class KnownDifference:
    label: str
    status: str
    reason: str
    fields: tuple[Difference, ...]


# Both profiles have these exact differences in the committed observations.
EXPECTED_DIFFERENCES = {
    'avx_fp_case_139': KnownDifference(
        'vdivps ymm faults with divide-by-zero unmasked in the upper half', '#XM', SIMD_FAULT,
        (Difference('mxcsr', 0x1d80, 0x1d84),),
    ),
    'avx_fp_case_140': KnownDifference(
        'vcmpss faults on an unmasked signalling comparison of QNaN', '#XM', SIMD_FAULT,
        (Difference('mxcsr', 0x1f00, 0x1f01),),
    ),
    'fma_case_110': KnownDifference(
        'vfmadd132ss unmasked invalid', '#XM', SIMD_FAULT,
        (Difference('mxcsr', 0x1f00, 0x1f01),),
    ),
    'fma_case_240': KnownDifference(
        'vfmadd132sd unmasked invalid', '#XM', SIMD_FAULT,
        (Difference('mxcsr', 0x1f00, 0x1f01),),
    ),
    'f16c_case_26': KnownDifference(
        'vcvtph2ps faults on an unmasked SNaN in the upper half', '#XM', SIMD_FAULT,
        (Difference('mxcsr', 0x1f00, 0x1f01),),
    ),
    'f16c_case_27': KnownDifference(
        'vcvtps2ph faults on unmasked overflow in the upper half', '#XM', SIMD_FAULT,
        (Difference('mxcsr', 0x1b80, 0x1b88),),
    ),
    'x87_case_87': KnownDifference(
        'FDIV raises unmasked divide-by-zero before FWAIT', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1800, 0x9884),),
    ),
    'x87_case_88': KnownDifference(
        'FMUL raises unmasked exact underflow before FWAIT', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('st[3]', 0x18000000000000000, 0x60008000000000000000),
         Difference('fsw', 0x1800, 0x9890),),
    ),
    'x87_case_89': KnownDifference(
        'FADD raises unmasked precision before FWAIT', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1800, 0x98a0),),
    ),
    'x87_case_114': KnownDifference(
        'FCOM raises unmasked invalid', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1800, 0x9881),),
    ),
    'x87_case_115': KnownDifference(
        'FUCOMI raises unmasked stack underflow', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1800, 0x98c1),),
    ),
    'x87_case_117': KnownDifference(
        'FUCOMIP raises unmasked denormal before FWAIT', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1a00, 0x9a82),),
    ),
    'x87_case_170': KnownDifference(
        'FISTP raises unmasked invalid before FWAIT', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1800, 0x9881),),
    ),
    'x87_case_211': KnownDifference(
        'FRNDINT raises unmasked precision', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('st[3]', 0x3fffc000000000000000, 0x40008000000000000000),
         Difference('fsw', 0x1800, 0x9aa0),),
    ),
    'x87_case_219': KnownDifference(
        'FXTRACT raises unmasked divide-by-zero', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1800, 0x9884),),
    ),
    'x87_case_225': KnownDifference(
        'FPREM raises unmasked invalid for a zero divisor', '#MF', X87_FAULT,
        (Difference('rip', 0x100100, 0x100102),
         Difference('fsw', 0x1800, 0x9881),),
    ),
}


def difference(name: str, expected: int | str | None, actual: int | str) -> list[Difference]:
    return [] if expected is None or expected == actual else [Difference(name, expected, actual)]


def array_difference(
    name: str, expected: list[int] | None, actual: list[int],
) -> Iterable[Difference]:
    if expected is not None:
        for i, (want, got) in enumerate(zip(expected, actual, strict=True)):
            yield from difference(f"{name}[{i}]", want, got)


def compare(case: Case, actual: Actual) -> list[Difference]:
    want = case.expected
    expected_status = want.fault or "ok"
    actual_status = actual.status
    if expected_status == "Alignment" and actual_status in {"#GP", "#AC"}:
        actual_status = "Alignment"
    if expected_status == "Unsupported" and (
        actual_status in {"#MF", "#XM"}
        or (actual_status == "#UD" and case.id in DECODE_REJECTIONS)
        or (actual_status == "#GP" and "ldmxcsr" in case.label.lower())
    ):
        actual_status = "Unsupported"
    diffs = difference("status", expected_status, actual_status)
    if diffs:
        return diffs
    diffs += difference("rip", want.rip, actual.rip)
    diffs += array_difference("gpr", want.gpr, actual.gpr)
    diffs += array_difference("xmm", want.xmm, actual.xmm)
    diffs += difference("flags", want.flags, actual.flags & want.flagMask)
    diffs += difference("mxcsr", want.mxcsr, actual.mxcsr)
    diffs += array_difference("data", want.data, actual.data)
    diffs += array_difference("stack", want.stack, actual.stack)
    if want.vectors is not None:
        diffs += array_difference("ymmh", want.vectors.ymmh, actual.ymmh)
        diffs += difference("fs", want.vectors.fs, actual.fs)
        diffs += difference("gs", want.vectors.gs, actual.gs)
    if want.evex is not None:
        diffs += array_difference("zmm", list(want.evex.zmm), actual.zmm)
        diffs += array_difference("k", list(want.evex.masks), actual.masks)
        diffs += difference("fop", 0, actual.fop)
        diffs += difference("fip", 0, actual.fip)
        diffs += difference("fdp", 0, actual.fdp)
    if want.x87 is not None:
        diffs += array_difference("st", want.x87.st, actual.st)
        diffs += difference("fcw", want.x87.fcw, actual.fcw)
        diffs += difference("fsw", want.x87.fsw, actual.fsw & want.x87Mask)
        diffs += difference("tags", want.x87.tags, actual.tags)
    return diffs


def validate_corpus(fixtures: list[Case], required: set[str]) -> None:
    labels = {case.id: case.label for case in fixtures}
    if len(labels) != len(fixtures):
        raise ValueError("duplicate fixture identifier")
    missing = required - labels.keys()
    extra = labels.keys() - required
    if missing or extra:
        raise ValueError(f"fixture membership differs from HOL replay: missing {sorted(missing)}, extra {sorted(extra)}")
    expected = DECODE_REJECTIONS | {
        case_id: known.label for case_id, known in EXPECTED_DIFFERENCES.items()
    }
    for case_id, label in expected.items():
        if case_id not in labels or labels[case_id] != label:
            raise ValueError(f"{case_id}: expected fixture identity changed")


def check_observation(case: Case, actual: Actual, profile: str) -> str:
    if actual.id != case.id:
        raise ValueError(f"{case.id}: Rattle returned a different case identity")
    diffs = compare(case, actual)
    known = EXPECTED_DIFFERENCES.get(case.id)
    if known is not None:
        changed = {diff.field for diff in set(diffs) ^ set(known.fields)}
        if actual.status != known.status:
            changed.add("status")
        if not changed:
            return "Expected FP difference"
        fields = ", ".join(sorted(changed))
        raise ValueError(f"{case.id} ({profile}): expected FP difference changed in {fields} ({known.reason})")
    if diffs:
        fields = ", ".join(f"{diff.field} {diff.hol!r} -> {diff.rattle!r}" for diff in diffs)
        raise ValueError(f"{case.id} ({profile}): unexpected difference in {fields}")
    return "Agree"


@dataclass(frozen=True)
class Request:
    fixture: Case
    manual: bool



def read_actual(stream: TextIO, case: Case) -> Actual:
    line = stream.readline()
    if not line:
        raise RuntimeError(f"{case.id}: Rattle produced no result")
    try:
        return Actual(**json.loads(line))
    except (TypeError, ValueError) as error:
        raise ValueError(f"{case.id}: invalid Rattle result: {line[:240].rstrip()!r}: {error}") from error


def record_observation(case: Case, actual: Actual, profile: str,
                       counts: Counter[tuple[str, str, str]], evex_errors: list[str]) -> None:
    try:
        result = check_observation(case, actual, profile)
    except ValueError as error:
        if case.slice != "Evex":
            raise
        evex_errors.append(f"{case.label}: {error}")
    else:
        chip = case.chip if case.slice == "Evex" else ""
        counts[chip, profile, result] += 1


def replay(rattle: Path, tests: Path) -> None:
    fixtures = list(cases(tests))
    validate_corpus(fixtures, replay_ids(tests))
    counts: Counter[tuple[str, str, str]] = Counter()
    evex_errors: list[str] = []
    lean = Path(__file__).with_name("rattle") / "Replay.lean"
    with subprocess.Popen(
        ["lake", "env", "lean", "--run", str(lean.resolve())], cwd=rattle,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
    ) as process:
        if process.stdin is None or process.stdout is None:
            raise RuntimeError("missing Rattle interpreter pipes")
        for case in fixtures:
            for manual, profile in ((False, "Measured"), (True, "Manual")):
                request = Request(case, manual)
                process.stdin.write(json.dumps(asdict(request), separators=(",", ":")) + "\n")
                process.stdin.flush()
                actual = read_actual(process.stdout, case)
                record_observation(case, actual, profile, counts, evex_errors)
        process.stdin.close()
        if process.wait() != 0:
            raise RuntimeError(f"Rattle interpreter exited {process.returncode}")
    for profile in ("Measured", "Manual"):
        print(f"{profile}: {counts['', profile, 'Agree']} agree; "
              f"{counts['', profile, 'Expected FP difference']} expected FP differences")
    for (chip, profile, result), count in sorted(counts.items()):
        if chip:
            print(f"AVX-512 {chip} {profile}: {count} {result.lower()}")
    if evex_errors:
        raise ValueError("\n".join(evex_errors))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rattle", type=Path, help="Rattle x86-model/x86-user/lean package")
    args = parser.parse_args()
    replay(args.rattle, Path(__file__).resolve().parent)


if __name__ == "__main__":
    main()
