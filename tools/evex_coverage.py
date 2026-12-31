"""Bounded x86-64-v4 operand coverage for the pinned XED and LLVM tools."""

from __future__ import annotations

import itertools
import random
import re
import subprocess
import tempfile
from collections import Counter
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import Protocol
from pathlib import Path

__all__ = ["EvexReport", "run_evex_gate"]

SEED = 5
# Stay separate from the tier 1–4 byte stream and its seed.
EVEX_MAPS = (1, 2, 3)
V4_SETS = ("AVX512F_", "AVX512BW_", "AVX512CD_", "AVX512DQ_")
TAIL = bytes.fromhex("53a5a5a5a5a5a5a5")
SCALE_ONE_TAIL = bytes([TAIL[0] & 0x3f]) + TAIL[1:]
ADDRESS_PREFIXES = b"\x26\x2e\x36\x3e\x64\x65\x67"
ROUNDING_MODES = ("", "rn", "rd", "ru", "rz")
SAE_DECORATORS = {"sae": ""} | {f"{mode}-sae": mode for mode in ROUNDING_MODES[1:]}


def _tier5_form(isa_set: str) -> bool:
    return isa_set.startswith(V4_SETS)


def _mnemonic(name: str) -> str:
    return name.lower().removesuffix("_c5")


@dataclass(frozen=True)
class _Partition:
    opcode_map: int
    w: int
    ll: int
    mod: int
    extension: bool
    mask: bool
    zero: bool
    decorator: bool
    sib_scale: int
    short_vex: bool


def _legacy_prefix_end(word: bytes) -> int:
    return len(word) - len(word.lstrip(ADDRESS_PREFIXES))


def _partition(word: bytes) -> _Partition:
    word = word[_legacy_prefix_end(word):]
    evex = word[0] == 0x62
    short_vex = word[0] == 0xc5
    p0, p1, p2, _, modrm = word[1:6] if evex else _vex_fields(word)
    mod = modrm >> 6
    sib_offset = 6 if evex else (4 if short_vex else 5)
    sib_scale = 1 << (word[sib_offset] >> 6) if mod != 3 and modrm & 7 == 4 else 0
    return _Partition(p0 & 7, p1 >> 7, (p2 >> 5) & 3, mod,
                      p0 >> 4 != 15 or not p2 & 8, bool(p2 & 7),
                      bool(p2 & 0x80), bool(p2 & 0x10), sib_scale, short_vex)


def _vex_fields(word: bytes) -> bytes:
    if word[0] == 0xc5:
        p1, opcode, modrm = word[1:4]
        p0 = 0x61 | (p1 & 0x80)
        p1 &= 0x7f
    else:
        p0, p1, opcode, modrm = word[1:5]
    return bytes([(p0 & 0xe7) | 0x10, p1, 8 | ((p1 & 4) << 3), opcode, modrm])


def _prefixes() -> list[bytes]:
    evex = [bytes([0x62, 0xf0 | m, (w << 7) | (v << 3) | 4 | pp,
                   (ll << 5) | (b << 4) | 8 | mask])
            for m, w, pp, v, ll, b, mask in itertools.product(
                EVEX_MAPS, range(2), range(4), (14, 15), range(4), range(2), (0, 1))]
    vex = [bytes([0xc4, 0xe0 | m, (w << 7) | (v << 3) | (l << 2) | pp])
           for m, w, pp, v, l in itertools.product((1, 3), range(2), range(4),
                                                   (14, 15), range(2))]
    short_vex = [bytes([0xc5, 0x80 | p1]) for _, p0, p1 in vex if p0 == 0xe1 and p1 < 0x80]
    return evex + vex + short_vex


def _operand_bytes() -> list[bytes]:
    operands = []
    for mod, reg in itertools.product(range(4), range(8)):
        modrm = (mod << 6) | (reg << 3)
        operands.append(bytes([modrm | 3]) + TAIL)
        if mod != 3:
            operands.extend(bytes([modrm | 4]) + tail for tail in (TAIL, SCALE_ONE_TAIL))
    return operands


def _discover(probe: Path, inventory: set[str]) -> dict[str, dict[_Partition, bytes]]:
    heads = _prefixes()
    operands = _operand_bytes()
    found: dict[str, dict[_Partition, bytes]] = {}
    with tempfile.TemporaryFile("w+") as feed:
        for head in heads:
            for operand in operands:
                feed.write(f"{head.hex()} {operand.hex()}\n")
        feed.seek(0)
        with subprocess.Popen([str(probe), "sweep"], stdin=feed, stdout=subprocess.PIPE,
                              text=True) as run:
            assert run.stdout is not None
            for line in run.stdout:
                row, opcode, length, form = line.split()
                if form not in inventory:
                    continue
                prefix, operand = divmod(int(row), len(operands))
                candidate = heads[prefix] + bytes.fromhex(opcode) + operands[operand]
                word = candidate[:int(length)]
                found.setdefault(form, {}).setdefault(_partition(word), word)
    if run.returncode:
        raise RuntimeError(f"xed_probe sweep exited with {run.returncode}")
    return found


def _variants(word: bytes, rng: random.Random) -> list[bytes]:
    if word[0] != 0x62:
        return [word]
    high_dest = word[:1] + bytes([word[1] ^ 0x10]) + word[2:]
    p2 = word[3]
    decorated = word[:3] + bytes([(p2 & ~7) | rng.randrange(2, 8)]) + word[4:]
    return [
        word,
        high_dest,
        word[:1] + bytes([word[1] ^ 0x80]) + word[2:],
        word[:1] + bytes([word[1] ^ 0x40]) + word[2:],
        word[:1] + bytes([word[1] ^ 0x20]) + word[2:],
        word[:3] + bytes([p2 ^ 8]) + word[4:],
        decorated,
        decorated[:3] + bytes([decorated[3] | 0x80]) + decorated[4:],
        *([b"\x67" + word, b"\x64" + word] if word[5] >> 6 != 3 else []),
    ]


def _sample_forms(probe: Path, inventory: set[str]) -> list[bytes]:
    """One seed per form and observed partition, plus bounded operand variants."""
    found = _discover(probe, inventory)
    rng = random.Random(SEED)
    words = {word for partitions in found.values() for word in partitions.values()}
    variants = {word: form for form, partitions in found.items()
                for word in _variants(next(iter(partitions.values())), rng) if word not in words}
    candidates = sorted(variants)
    for word, reading in zip(candidates, _xed_records(probe, candidates), strict=True):
        if reading and reading.form == variants[word] and not _apx(word, reading):
            words.add(word)
    return sorted(words)


@dataclass(frozen=True)
class _Register:
    name: str


@dataclass(frozen=True)
class _Memory:
    segment: str
    base: str
    index: str
    scale: int
    displacement: int
    bits: int


@dataclass(frozen=True)
class _Immediate:
    value: int


_Operand = _Register | _Memory | _Immediate


@dataclass(frozen=True)
class _Instruction:
    length: int
    mnemonic: str
    operands: tuple[_Operand, ...]
    mask: int
    zeroing: bool
    broadcast: int
    rounding: str
    sae: bool


@dataclass(frozen=True)
class _Xed:
    form: str
    instruction: _Instruction
    apx: bool
    vector_bits: int
    element_bits: tuple[int, ...]
    displacement_bits: int
    address_bits: int


def _xed_record(line: str) -> _Xed | None:
    if line.startswith("- "):
        return None
    length, form, mnemonic, vl, apx, mask, zero, broadcast, rc, sae, *fields = line.split()
    operands: list[_Operand] = []
    elements = []
    displacement_bits = address_bits = 0
    for field in fields:
        match field.lower().split(","):
            case ["r", reg, bits]:
                operands.append(_Register(reg))
                elements.append(int(bits))
            case ["i", immediate]:
                operands.append(_Immediate(int(immediate)))
                elements.append(0)
            case ["m", seg, base, index, scale, disp, raw, address, size, bits]:
                seg, base, index = ("" if reg == "invalid" else reg for reg in (seg, base, index))
                operands.append(_Memory(seg, base, index, int(scale) if index else 0,
                                        int(disp), int(size)))
                displacement_bits, address_bits = int(raw), int(address)
                elements.append(int(bits))
            case _:
                raise ValueError(f"unsupported XED operand: {field}")
    insn = _Instruction(int(length), _mnemonic(mnemonic), tuple(operands),
                        int(mask), bool(int(zero)), int(broadcast),
                        ROUNDING_MODES[int(rc)], bool(int(sae)))
    return _Xed(form, insn, bool(int(apx)), int(vl), tuple(elements),
                displacement_bits, address_bits)


def _xed_records(probe: Path, words: list[bytes]) -> list[_Xed | None]:
    proc = subprocess.run([str(probe), "operands"], check=True, capture_output=True, text=True,
                          input="".join(word.hex() + "\n" for word in words))
    lines = proc.stdout.splitlines()
    if len(lines) != len(words):
        raise RuntimeError(f"XED returned {len(lines)} observations for {len(words)} words")
    return [_xed_record(line) for line in lines]


_SIZES = dict(byte=8, word=16, dword=32, qword=64, xmmword=128, ymmword=256, zmmword=512)
_MEM = re.compile(r"(?:(\w+) ptr )?(?:(\w+):)?\[([^]]+)\]")
_DECORATOR = re.compile(r"\{([^}]+)\}")
_REGISTER = re.compile(r"[a-z][a-z0-9]*")


def _llvm_memory(op: str) -> _Memory:
    match = _MEM.fullmatch(op)
    if match is None:
        raise ValueError(f"unsupported LLVM memory operand: {op}")
    size, segment, expression = match.groups()
    base = index = ""
    scale = disp = 0
    for term in expression.replace(" ", "").replace("-", "+-").split("+"):
        if not term:
            continue
        if "*" in term:
            multiple, index = term.split("*")
            scale = int(multiple)
        elif _REGISTER.fullmatch(term):
            if base:
                index, scale = term, 1
            else:
                base = term
        else:
            disp += int(term, 0)
    return _Memory(segment or "", base, index, scale, disp, _SIZES[size] if size else 0)


def _llvm_record(length: int, text: str) -> _Instruction:
    mnemonic, _, source = text.partition("#")[0].partition("\t")
    mnemonic = mnemonic.removeprefix("addr32 ")
    operands: list[_Operand] = []
    mask = broadcast = 0
    zero = sae = False
    rounding = ""
    for decorated in source.split(","):
        for decoration in _DECORATOR.findall(decorated):
            value = decoration.removeprefix("%")
            if value.startswith("k"):
                mask = int(value[1:])
            elif value == "z":
                zero = True
            elif value.startswith("1to"):
                broadcast = int(value[3:])
            elif value in SAE_DECORATORS:
                rounding, sae = SAE_DECORATORS[value], True
            else:
                raise ValueError(f"unsupported LLVM decorator: {value}")
        op = _DECORATOR.sub("", decorated).strip()
        if not op:
            continue
        if "[" in op:
            operands.append(_llvm_memory(op))
        elif _REGISTER.fullmatch(op):
            operands.append(_Register(op))
        else:
            operands.append(_Immediate(int(op, 0)))
    return _Instruction(length, mnemonic, tuple(operands), mask, zero, broadcast, rounding, sae)


def _evex_offset(word: bytes) -> int | None:
    offset = _legacy_prefix_end(word)
    return offset if word.startswith(b"\x62", offset) else None


def _apx(word: bytes, xed: _Xed | None) -> bool:
    if xed and xed.apx:
        return True
    offset = _evex_offset(word)
    if offset is None or len(word) < offset + 6:
        return word.startswith(b"\xd5")
    p0, p1, _, _, modrm = word[offset + 1:offset + 6]
    return bool(p0 & 8 or p0 & 7 == 4 or (modrm >> 6 != 3 and not p1 & 4))


@dataclass(frozen=True)
class _Case:
    word: bytes
    scope: str
    reason: str

    def __post_init__(self) -> None:
        if self.scope not in ("positive", "reserved", "apx", "outside"):
            raise ValueError(f"{self.word.hex()}: unknown EVEX scope {self.scope}")


@dataclass(frozen=True)
class _Adjudication:
    word: bytes
    action: str
    clause: str
    reference: str

    def __post_init__(self) -> None:
        if self.action not in ("reject", "ignore-w", "ignore-b", "ignore-er-packed", "ignore-er-scalar"):
            raise ValueError(f"{self.word.hex()}: unknown adjudication {self.action}")

    def canonical(self, word: bytes) -> bytes | None:
        start = _evex_offset(word)
        if start is None or self.action == "reject":
            return None
        prefix = word[start:start + 6]
        if len(prefix) < 6:
            return None
        if ((prefix[1] & 7, prefix[2] & 0x83, prefix[4]) !=
                (self.word[1] & 7, self.word[2] & 0x83, self.word[4])):
            return None
        fixed = bytearray(word)
        if self.action == "ignore-w":
            fixed[start + 2] &= 0x7f
        elif self.action == "ignore-b":
            if prefix[5] >> 6 != 3:
                return None
            fixed[start + 1] |= 0x20
        elif prefix[5] >> 6 == 3 and prefix[3] & 0x10:
            fixed[start + 3] &= ~0x70
            if self.action == "ignore-er-packed":
                fixed[start + 3] |= 0x40
        return bytes(fixed) if fixed != word else None


class _Reading(Protocol):
    @property
    def length(self) -> int | None: ...

    @property
    def text(self) -> str: ...


_Decoder = Callable[[list[bytes]], Sequence[_Reading]]


@dataclass(frozen=True)
class _Observation:
    case: _Case
    xed: _Xed | None
    llvm: _Instruction | None
    hol: _Reading | None


@dataclass(frozen=True)
class EvexReport:
    seed: int
    words: int
    forms: dict[str, str]
    groups: dict[str, int]
    adjudicated: dict[str, int]
    errors: list[str]

    def require_pass(self) -> None:
        if self.errors:
            raise SystemExit("\n".join(self.errors[:20]) +
                             f"\n{len(self.errors)} EVEX coverage failures")


def _rows(path: Path) -> list[list[str]]:
    return [line.split("\t") for line in path.read_text().splitlines()
            if line and not line.startswith("#")]


def _boundaries(path: Path) -> list[_Case]:
    return [_Case(bytes.fromhex(word), scope, reason) for word, scope, reason in _rows(path)]


def _adjudications(path: Path) -> list[_Adjudication]:
    return [_Adjudication(bytes.fromhex(word), action, clause, citation)
            for word, action, clause, citation in _rows(path)]


def _recorded_words(directory: Path, rules: list[_Adjudication]) -> set[bytes]:
    vendors = ("GenuineIntel", "AuthenticAMD")
    expected = {rule.word: "#UD" if rule.action == "reject" else "executed" for rule in rules}
    by_vendor: dict[str, set[bytes]] = {vendor: set() for vendor in vendors}
    for path in sorted(directory.glob("*.txt")):
        lines = path.read_text().splitlines()
        captures = dict(match.groups() for line in lines
                        if (match := re.fullmatch(r"EVEX ([0-9a-f]+) (executed|#UD)", line)))
        if captures.get("62f1744858c2") != "executed":
            continue
        vendor = next(line.split()[2] for line in lines if line.startswith("CPU vendor "))
        by_vendor[vendor].update(word for word, outcome in expected.items()
                                 if captures.get(word.hex()) == outcome)
    return by_vendor[vendors[0]] & by_vendor[vendors[1]]


def _scope(word: bytes, xed: _Xed | None, forms: dict[str, str]) -> str:
    if _apx(word, xed):
        return "apx"
    if xed is None:
        return "reserved"
    if xed.instruction.length != len(word):
        return "wrong instruction length"
    return "positive" if xed.form in forms else "outside"


def _check_hol(observation: _Observation, *, enabled: bool) -> str:
    case, xed, hol = observation.case, observation.xed, observation.hol
    if hol is None:
        return "missing decode in enabled family" if enabled else ""
    if hol.length is None:
        return "missing decode in enabled family" if enabled else ""
    if case.scope != "positive":
        return f"HOL accepted {case.scope} encoding ({case.reason})"
    if not enabled:
        return "HOL decoded a family that is still disabled"
    # The HOL formatter for enabled families emits the same structured fields
    # as the reference record, omitting the XED-specific iform and APX flag.
    if not hol.text.startswith("EVEX "):
        return "HOL returned no structured EVEX operands"
    assert xed is not None
    mnemonic, vl, *operands = hol.text.removeprefix("EVEX ").split()
    normalized = _xed_record(f"{hol.length} {xed.form} {mnemonic} {vl} 0 {' '.join(operands)}")
    if normalized != xed:
        return f"HOL operands {normalized} differ from reference {xed}"
    return ""


def _check_references(observation: _Observation, scope: str,
                      adjudications: list[_Adjudication], recorded: set[bytes],
                      canonical: dict[bytes, _Instruction | None],
                      decisions: Counter[str]) -> str:
    case, xed, llvm = observation.case, observation.xed, observation.llvm
    word = case.word
    if scope != case.scope:
        return f"expected {case.scope}, XED classified {scope} ({case.reason})"
    expected = xed.instruction if xed else None
    if expected == llvm:
        return ""
    for rule in adjudications:
        if rule.word not in recorded:
            continue
        if rule.action == "reject" and rule.word == word and expected is None and scope == "reserved":
            decisions[rule.word.hex()] += 1
            return ""
        replacement = rule.canonical(word)
        if scope == "positive" and expected and llvm is None and replacement:
            if canonical[replacement] == expected:
                decisions[rule.word.hex()] += 1
                return ""
    return f"unexplained XED/LLVM split: {expected} vs {llvm} ({case.reason})"


def _score(observations: list[_Observation], forms: dict[str, str], enabled: frozenset[str],
           adjudications: list[_Adjudication], recorded: set[bytes],
           canonical: dict[bytes, _Instruction | None]) -> EvexReport:
    errors = [f"unknown enabled EVEX family: {name}" for name in sorted(enabled - set(forms.values()))]
    reached: set[str] = set()
    groups: set[tuple[str, _Partition]] = set()
    decisions: Counter[str] = Counter()
    for observation in observations:
        case, xed = observation.case, observation.xed
        word = case.word
        scope = _scope(word, xed, forms)
        reference_error = _check_references(observation, scope, adjudications, recorded, canonical,
                                            decisions)
        if reference_error:
            errors.append(f"{word.hex()}: {reference_error}")
        is_v4 = scope == case.scope == "positive" and xed is not None
        if is_v4 and xed:
            reached.add(xed.form)
            groups.add((xed.form, _partition(word)))

        is_enabled = bool(is_v4 and xed and forms[xed.form] in enabled)
        failure = _check_hol(observation, enabled=is_enabled)
        if failure:
            errors.append(f"{word.hex()}: {failure}")

    reporting = {}
    for form, family in forms.items():
        if form in reached:
            reporting[form] = "enabled" if family in enabled else "unimplemented"
        else:
            reporting[form] = "unreached"
            if family in enabled:
                errors.append(f"{form}: unreached form in enabled family")
    group_counts = Counter(str(partition) for _, partition in groups)
    return EvexReport(SEED, len(observations), reporting, dict(sorted(group_counts.items())),
                      dict(sorted(decisions.items())), errors)


def _llvm_records(words: list[bytes], disassemble: _Decoder) -> list[_Instruction | None]:
    return [_llvm_record(reading.length, reading.text) if reading.length is not None else None
            for reading in disassemble(words)]


def run_evex_gate(probe: Path, tests: Path, hol: _Decoder, llvm: _Decoder,
                  enabled: frozenset[str]) -> EvexReport:
    inventory = subprocess.check_output([str(probe), "iforms"], text=True)
    forms = {name: _mnemonic(iclass) for name, iclass, isa in
             (line.split() for line in inventory.splitlines()) if _tier5_form(isa)}
    cases = _boundaries(tests / "evex-boundaries.tsv")
    authored = {case.word for case in cases}
    cases.extend(_Case(word, "positive", "pinned XED sweep")
                 for word in _sample_forms(probe, set(forms)) if word not in authored)
    words = [case.word for case in cases]
    xed = _xed_records(probe, words)
    disassembly = _llvm_records(words, llvm)
    rules = _adjudications(tests / "evex-adjudications.tsv")
    recorded = _recorded_words(tests / "evex-observations", rules)
    canonical_words = sorted({canonical for word, original in zip(words, disassembly, strict=True)
                              if original is None for rule in rules
                              if (canonical := rule.canonical(word)) is not None})
    canonical = dict(zip(canonical_words, _llvm_records(canonical_words, llvm), strict=True))
    required = [case.word for case, reading in zip(cases, xed, strict=True)
                if case.word in authored or (reading and forms.get(reading.form) in enabled)]
    model = dict(zip(required, hol(required), strict=True))
    observations = [_Observation(case, x, llvm_record, model.get(case.word))
                    for case, x, llvm_record in zip(cases, xed, disassembly, strict=True)]
    return _score(observations, forms, enabled, rules, recorded, canonical)
