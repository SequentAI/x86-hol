import re
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator

from cases import OUTCOME_MASK, EvexState, X87State
from evex_cases import evex_cases
from evex_native import EvexReplay, recorded_replays
from native_exec import prot
from generate_exec import render_x87_slice5
from x87_slice5 import recorded_cases

GROUPS = (
    ("Integer", ("Exec",)),
    ("SSE and AVX", ("Fp", "Avx", "AvxFp", "Fma", "F16c", "Gather")),
    ("x87 and MMX", ("X87", "X87Slice5", "Mmx")),
    ("Stateless SIMD", ("StatelessLegacy", "StatelessVex", "StatelessSha")),
)
DEFINITION = re.compile(
    r"\(\* ([^\n]*?) \*\)\nDefinition (\w+)_def\[nocompute\]:\n  .*? =\n(.*?)\nEnd",
    re.DOTALL,
)
WORD = re.compile(r"(0x[\da-fA-F]+|[0-9]+)w")
REPLAY_RANGE = re.compile(
    r'x86CaseReplayLib\.check\s+\(DB\.fetch "\w+"\)\s+"(\w+)"\s+(\d+)\s+(\d+)'
)


def number(term: str) -> int:
    match = WORD.fullmatch(term)
    if match is None:
        raise ValueError(f"expected HOL word, got {term}")
    return int(match[1], 16 if match[1].startswith("0x") else 10)


def words(term: str) -> list[int]:
    match = re.fullmatch(r"\(bytes_of_num (\d+) (0x[\da-fA-F]+)\)", term)
    if match:
        return list(int(match[2], 16).to_bytes(int(match[1]), "little"))
    if not term.startswith("[") or not term.endswith("]"):
        raise ValueError(f"expected word list, got {term}")
    return [number(word.strip()) for word in term[1:-1].split(";") if word.strip()]


def tuple_fields(term: str) -> list[str]:
    if not term.startswith("(") or not term.endswith(")"):
        raise ValueError(f"expected tuple, got {term}")
    fields: list[str] = []
    depth = 0
    start = 1
    for index in range(1, len(term) - 1):
        char = term[index]
        if char in "([<":
            depth += 1
        elif char in ")]>":
            depth -= 1
        elif char == "," and depth == 0:
            fields.append(term[start:index].strip())
            start = index + 1
    if depth != 0:
        raise ValueError(f"unbalanced tuple: {term}")
    return [*fields, term[start:-1].strip()]


def permissions(term: str) -> int:
    match = re.fullmatch(r"perm ([TF]) ([TF]) ([TF])", term)
    if match is None:
        raise ValueError(f"expected permissions, got {term}")
    return sum(1 << bit for bit, value in enumerate(match.groups()) if value == "T")


@dataclass(frozen=True)
class X87:
    st: list[int]
    fcw: int
    fsw: int
    tags: int

    def __post_init__(self) -> None:
        if len(self.st) != 8 or any(not 0 <= x < 1 << 80 for x in self.st):
            raise ValueError("expected eight 80-bit x87 registers")

    @classmethod
    def read(cls, term: str) -> "X87":
        st, fcw, fsw, tags = tuple_fields(term)
        return cls(words(st), number(fcw), number(fsw), number(tags))


@dataclass(frozen=True)
class Vectors:
    ymmh: list[int]
    fs: int
    gs: int

    def __post_init__(self) -> None:
        if len(self.ymmh) != 16 or any(not 0 <= x < 1 << 128 for x in self.ymmh):
            raise ValueError("expected sixteen 128-bit YMM upper halves")

    @classmethod
    def read(cls, term: str) -> "Vectors":
        ymmh, fs, gs = tuple_fields(term)
        return cls(words(ymmh), number(fs), number(gs))


@dataclass(frozen=True)
class State:
    rip: int
    gpr: list[int]
    xmm: list[int]
    flags: int
    data: list[int]
    ret: int
    dataPerm: int
    stackPerm: int
    mxcsr: int
    vectors: Vectors
    x87: X87
    evex: EvexState | None = None

    def __post_init__(self) -> None:
        if len(self.gpr) != 16 or any(not 0 <= x < 1 << 64 for x in self.gpr):
            raise ValueError("expected sixteen 64-bit general-purpose registers")
        if len(self.xmm) != 16 or any(not 0 <= x < 1 << 128 for x in self.xmm):
            raise ValueError("expected sixteen 128-bit XMM registers")
        if self.flags & ~0x8D5:
            raise ValueError(f"unsupported input flag bits: {self.flags:#x}")
        if any(not 0 <= x < 256 for x in self.data):
            raise ValueError("data window contains a non-byte value")

    @classmethod
    def read(cls, term: str, mxcsr: int, vectors: Vectors, x87: X87) -> "State":
        rip, gpr, xmm, flags, data, ret, dp, sp = tuple_fields(term)
        return cls(
            number(rip), words(gpr), words(xmm), number(flags), words(data),
            number(ret), permissions(dp), permissions(sp), mxcsr, vectors, x87,
        )


@dataclass(frozen=True)
class Expected:
    rip: int | None
    gpr: list[int] | None
    xmm: list[int] | None
    flags: int | None
    flagMask: int
    fault: str | None
    mxcsr: int | None
    vectors: Vectors | None
    x87: X87 | None
    x87Mask: int
    data: list[int] | None
    stack: list[int] | None
    evex: EvexState | None = None

    @classmethod
    def read(
        cls, term: str, mxcsr: int, vectors: Vectors | None, x87: X87 | None,
        x87_mask: int, fault_rip: int | None, data: list[int] | None, stack: list[int] | None,
    ) -> "Expected":
        if term.startswith("Faulted "):
            return cls(None if fault_rip is None else fault_rip, None, None, None, 0,
                       term.removeprefix("Faulted "), mxcsr, vectors, x87, x87_mask, data, stack)
        match = re.fullmatch(r"Reached\s+(\S+)\s+(\[[^\]]*\])\s+(\[[^\]]*\])\s+(\S+)\s+(\S+)", term)
        if match is None:
            raise ValueError(f"expected outcome, got {term}")
        rip, gpr, xmm, flags, mask = match.groups()
        if fault_rip is not None and fault_rip != number(rip):
            raise ValueError(f"inconsistent expected RIP: {term}")
        return cls(number(rip), words(gpr), words(xmm), number(flags), number(mask), None,
                   mxcsr, vectors, x87, x87_mask, data, stack)


@dataclass(frozen=True)
class Case:
    id: str
    label: str
    family: str
    slice: str
    bytes: list[int]
    start: State
    expected: Expected
    chip: str
    single: bool
    avx512Features: int = 0
    projectFault: bool = False

    def __post_init__(self) -> None:
        if any(not 0 <= value < 256 for value in self.bytes):
            raise ValueError(f"{self.id}: invalid instruction byte list")


def case_from_definition(
    family: str, slice_name: str, label: str, name: str, term: str,
    x87_profiles: dict[str, str],
) -> Case:
    term = term.strip()
    mxcsr = want_mxcsr = 0x1F80
    vectors = Vectors([0] * 16, 0, 0)
    want_vectors = None
    x87 = X87([0] * 8, 0x037F, 0, 0)
    want_x87 = None
    final_x87_term = None
    x87_mask = 0
    fault_rip = None
    chip = "zen4"
    if slice_name == "StatelessVex" and label.lower().startswith("vpdp"):
        chip = "graniteRapids"
    compare_fault_state = True
    if slice_name == "StatelessSha":
        profile, term = tuple_fields(term)
        _, unaligned = tuple_fields(profile)
        chip = "zen4" if unaligned == "T" else "graniteRapids"
    if slice_name in {"Fp", "AvxFp", "Fma", "F16c", "StatelessLegacy", "StatelessVex", "StatelessSha"}:
        initial, final, term = tuple_fields(term)
        mxcsr, want_mxcsr = number(initial), number(final)
    if slice_name in {"Avx", "AvxFp", "Fma", "F16c", "Gather", "StatelessVex"}:
        initial, final, term = tuple_fields(term)
        vectors = Vectors.read(initial)
        want_vectors = Vectors.read(final.removeprefix("SOME ")) if final != "NONE" else None
    if slice_name == "X87Slice5":
        if term not in x87_profiles:
            raise ValueError(f"{name}: no recorded x87 profile for this fixture")
        chip = x87_profiles[term]
        _, final, term = tuple_fields(term)
        want_mxcsr = number(final)
        compare_fault_state = False
    if slice_name == "Mmx":
        final, term = tuple_fields(term)
        want_mxcsr = number(final)
        compare_fault_state = False
    if slice_name in {"X87", "X87Slice5", "Mmx"}:
        initial, final_x87_term, mask, stop, word, term = tuple_fields(term)
        fault_rip = number(stop)
        x87, x87_mask = X87.read(initial), number(mask)
        mxcsr = number(word)
        if slice_name == "X87":
            want_mxcsr = mxcsr
    instructions, start, outcome, data, stack = tuple_fields(term)
    final_data, final_stack = words(data), words(stack)
    if outcome.startswith("Faulted ") and not compare_fault_state:
        want_mxcsr = final_data = final_stack = None
    elif final_x87_term is not None:
        want_x87 = X87.read(final_x87_term)
    expected = Expected.read(
        outcome, want_mxcsr, want_vectors, want_x87, x87_mask, fault_rip, final_data, final_stack,
    )
    state = State.read(start, mxcsr, vectors, x87)
    if family == "Integer" and any(state.xmm):
        family = "Legacy SSE"
    single = slice_name in {"AvxFp", "Fma", "F16c", "StatelessVex"}
    return Case(name, label, family, slice_name, words(instructions), state, expected, chip, single)



EVEX_CHIPS = {
    ("AuthenticAMD", 0xA10F11): "zen4",
    ("AuthenticAMD", 0xB00F21): "zen5",
    ("GenuineIntel", 0x50654): "skylake",
    ("GenuineIntel", 0x50657): "cascadeLake",
    ("GenuineIntel", 0x606A6): "iceLake",
    ("GenuineIntel", 0x806F8): "sapphireRapids",
    ("GenuineIntel", 0xC06F2): "emeraldRapids",
    ("GenuineIntel", 0xA06D1): "graniteRapids",
}

EVEX_FAULTS = {
    "fetch": "Fetch", "load": "Load", "store": "Store", "divide": "Divide",
    "alignment": "Alignment", "unsupported": "#UD", "simd": "#XM", "x87": "#MF",
}


def evex_fixture(index: int, row: EvexReplay) -> Case:
    case, outcome = row.case, row.outcome
    assert case.evex is not None and case.avx is not None
    assert outcome.evex is not None and outcome.avx is not None and outcome.x87 is not None
    initial_x87 = case.x87 or X87State()
    initial = State(
        case.entry, case.regs, case.xmm, case.flags, list(case.data), case.ret_addr,
        prot(case.data_prot), prot(case.stack_prot), case.mxcsr,
        Vectors([0] * 16, case.avx.fs_base, case.avx.gs_base),
        X87(list(initial_x87.st), initial_x87.fcw, initial_x87.fsw, initial_x87.tags),
        case.evex,
    )
    fault = None if outcome.fault is None else EVEX_FAULTS[outcome.fault]
    if row.project_fault:
        expected = Expected(outcome.rip, None, None, None, 0, fault, None, None, None, 0, None, None)
    else:
        mask = OUTCOME_MASK & ~case.undefined
        expected = Expected(
            outcome.rip, list(outcome.regs), list(outcome.xmm), outcome.flags & mask, mask,
            fault, outcome.mxcsr, Vectors(list(outcome.avx.ymmh), outcome.avx.fs_base, outcome.avx.gs_base),
            X87(list(outcome.x87.st), outcome.x87.fcw, outcome.x87.fsw, outcome.x87.tags), 0xFFFF,
            list(outcome.data), list(outcome.stack), outcome.evex,
        )
    key = (row.cpu.vendor, row.cpu.signature)
    if key not in EVEX_CHIPS:
        raise ValueError(f"{row.label}: no matching Rattle chip profile")
    chip = EVEX_CHIPS[key]
    return Case(f"evex_case_{index}", row.label, "AVX-512", "Evex", list(case.code), initial,
                expected, chip, case.single, int(row.cpu.available), row.project_fault)

def x87_profiles() -> dict[str, str]:
    profiles: dict[str, str] = {}
    for vendor, fixtures in recorded_cases():
        if vendor not in {"AuthenticAMD", "GenuineIntel"}:
            raise ValueError(f"unknown x87 recording vendor: {vendor}")
        for fixture in fixtures:
            body = "\n".join(render_x87_slice5(fixture)).strip()
            if vendor == "AuthenticAMD":
                profiles[body] = "zen3"
            elif body not in profiles:
                profiles[body] = "iceLake"
    return profiles


def cases(tests: Path) -> Iterator[Case]:
    profiles = x87_profiles()
    for family, slices in GROUPS:
        for slice_name in slices:
            paths = sorted(tests.glob(f"x86{slice_name}Cases[0-9]*Script.sml"))
            if not paths:
                raise ValueError(f"missing {slice_name} case theories")
            for path in paths:
                source = path.read_text()
                definitions = list(DEFINITION.finditer(source))
                if len(definitions) != source.count("_def[nocompute]:"):
                    raise ValueError(f"unparsed case definition in {path}")
                for definition in definitions:
                    yield case_from_definition(family, slice_name, *definition.groups(), profiles)

    for index, row in enumerate(recorded_replays(tests, evex_cases())):
        yield evex_fixture(index, row)


def replay_ids(tests: Path) -> set[str]:
    """The fixture identifiers required by the HOL replay theories."""
    return {
        f"{stem}_{index}"
        for path in tests.glob("x86*Test*Script.sml")
        for stem, first, count in REPLAY_RANGE.findall(path.read_text())
        for index in range(int(first), int(first) + int(count))
    }
