from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path
import re
import struct

from cases import DATA_BASE, RDI, RSP, STACK_TOP, ExecCase, X87State

__all__ = ["Slice5Case", "recorded_cases"]

_RECORDS = Path(__file__).with_name("x87-observations")
_ONE = 0x3FFF8000000000000000
_SIGN = 1 << 79
_INDEFINITE = 0xFFFFC000000000000000
_X87_RESULT = 0xBAFF
_TRIG_RESULT = 0xBEFF
_IMAGE_OFFSET = 512
_OPCODES = {
    "fsin": (0xFE, "X87Sin"), "fcos": (0xFF, "X87Cos"),
    "fsincos": (0xFB, "X87SinCos"), "fptan": (0xF2, "X87Tan"),
    "fpatan": (0xF3, "X87Atan"), "f2xm1": (0xF0, "X87Exp2m1"),
    "fyl2x": (0xF1, "X87Log2"), "fyl2xp1": (0xF9, "X87Log2p1"),
    "fprem": (0xF8, ""), "fprem1": (0xF5, ""),
}
_ARITHMETIC_ROW = re.compile(
    r"(\w+) x=([0-9a-f]+)(?: y=([0-9a-f]+))? fsw=([0-9a-f]+) ftw=([0-9a-f]+)"
    r" st0=([0-9a-f]+)(?: st1=([0-9a-f]+))?"
)


def _bool(value: bool) -> str:
    return "T" if value else "F"


def _word(value: int) -> str:
    return f"0x{value:x}w"


@dataclass(frozen=True)
class _Pointers:
    ip: int
    dp: int
    opcode: int

    @classmethod
    def from_image(cls, image: bytes, layout: str) -> "_Pointers":
        if layout == "X87Env16":
            return cls(int.from_bytes(image[6:8], "little"), int.from_bytes(image[10:12], "little"), 0)
        if layout == "X87Env32":
            return cls(int.from_bytes(image[12:16], "little"), int.from_bytes(image[20:24], "little"),
                       int.from_bytes(image[18:20], "little") & 0x7FF)
        width = 8 if layout == "X87Fx64" else 4
        return cls(int.from_bytes(image[8:8 + width], "little"),
                   int.from_bytes(image[16:16 + width], "little"),
                   int.from_bytes(image[6:8], "little") & 0x7FF)

    def term(self) -> str:
        return f"<| ip := {_word(self.ip)}; dp := {_word(self.dp)}; opcode := {_word(self.opcode)} |>"


@dataclass(frozen=True)
class _SaveProfile:
    layout: str
    pending: bool
    before: _Pointers
    saved: _Pointers
    restored_selectors: tuple[int, int]
    cs: int
    ds: int
    mxcsr_mask: int | None

    @classmethod
    def from_images(cls, layout: str, saved: bytes, initial: bytes, *,
                    from_narrow: bool = False) -> "_SaveProfile":
        slots = {"X87Env16": (8, 12), "X87Env32": (16, 24), "X87Fx32": (12, 20)}
        cs, ds = (int.from_bytes(saved[offset:offset + 2], "little")
                  for offset in slots.get(layout, (0, 0)))
        restored_selectors = (int.from_bytes(initial[12:14], "little"),
                              int.from_bytes(initial[20:22], "little")) if from_narrow else (0, 0)
        fcw, fsw = struct.unpack_from("<HH", initial)
        return cls(layout, bool(fsw & ~fcw & 0x3F),
                   _Pointers.from_image(initial, "X87Fx32" if from_narrow else "X87Fx64"),
                   _Pointers.from_image(saved, layout), restored_selectors, cs, ds,
                   int.from_bytes(saved[28:32], "little") if layout.startswith("X87Fx") else None)

    def entries(self) -> tuple[str, str, str]:
        cs, ds = self.restored_selectors
        context = (f"<| last_instruction := NONE; last_operand := NONE; "
                   f"restored_selectors := ({_word(cs)}, {_word(ds)}) |>")
        key = f"({self.layout}, {_bool(self.pending)}, {self.before.term()}, {context})"
        mask = "NONE" if self.mxcsr_mask is None else f"SOME {_word(self.mxcsr_mask)}"
        return (f"[({key}, {self.saved.term()})]",
                f"[({key}, ({_word(self.cs)}, {_word(self.ds)}))]",
                mask)


@dataclass(frozen=True)
class _Arithmetic:
    name: str
    x: int
    y: int | None
    fsw: int
    tags: int
    st0: int
    st1: int | None

    @classmethod
    def parse(cls, fields: tuple[str | None, ...]) -> "_Arithmetic":
        name, x, y, fsw, tags, st0, st1 = fields
        assert name and x and fsw and tags and st0
        return cls(name, int(x, 16), int(y, 16) if y else None,
                   int(fsw, 16), int(tags, 16), int(st0, 16), int(st1, 16) if st1 else None)

    def initial(self) -> X87State:
        registers = (0,) * 6 + (self.y or 0, self.x)
        if self.y is None:
            return X87State(registers, fsw=7 << 11, tags=0x80)
        return X87State(registers[:-2] + (self.x, self.y), fsw=6 << 11, tags=0xC0)

    def observed(self, initial: X87State) -> X87State:
        top = (self.fsw >> 11) & 7
        regs = list(initial.st)
        regs[top] = self.st0
        if self.st1 is not None:
            regs[(top + 1) % 8] = self.st1
        return replace(initial, st=tuple(regs), fsw=self.fsw, tags=self.tags)

    def entries(self) -> tuple[str, str]:
        if self.name in ("fprem", "fprem1"):
            if self.fsw & 0x400:
                return "[]", f"[(({_bool(self.name == 'fprem1')}, {_word(self.x)}, {_word(self.y or 0)}), {_word(self.st0)})]"
            return "[]", "[]"
        if (self.x in (0, _SIGN, 0x403E8000000000000000)
                or self.name == "fyl2x" and self.x & _SIGN):
            return "[]", "[]"
        selector = _OPCODES[self.name][1]
        push = self.name in ("fsincos", "fptan")
        value = self.st1 if push else self.st0
        assert value is not None
        return (f"[(({selector}, 0x037fw, {_word(self.x)}, {_word(self.y or 0)}), "
                f"({_word(value)}, {_word(self.st0 if push else 0)}, "
                f"{_word(self.fsw & 0x3F)}, {_bool(bool(self.fsw & 0x200))}))]", "[]")

    def check_partial(self, result: int) -> None:
        assert self.y is not None
        x, y, rem = map(_value, (self.x, self.y, result))
        gap = ((self.x >> 64) & 0x7FFF) - ((self.y >> 64) & 0x7FFF)
        if rem == x or not any(
            rem == x - y * int((x / y) / (1 << (gap - n))) * (1 << (gap - n))
            for n in range(32, 64)
        ):
            raise ValueError(f"{self.name} produced an invalid partial remainder {_word(result)}")


def _value(word: int) -> Fraction:
    magnitude = word & ((1 << 64) - 1)
    exp = max(1, (word >> 64) & 0x7FFF) - 16383 - 63
    return (-1 if word & _SIGN else 1) * magnitude * (Fraction(2) ** exp)


@dataclass(frozen=True)
class Slice5Case:
    case: ExecCase
    expected: X87State
    data: bytes
    xmm: tuple[int, ...]
    mxcsr: int
    arithmetic: _Arithmetic | None = None
    save: _SaveProfile | None = None

    def cpu_term(self) -> str:
        trans, partial = self.arithmetic.entries() if self.arithmetic else ("[]", "[]")
        pointers, selectors, mxcsr = self.save.entries() if self.save else ("[]", "[]", "NONE")
        if trans == partial == pointers == "[]":
            return "CpuFault"
        return (f"CpuX87 <| trans := {trans}; partial := {partial}; invalid_bcd := []; "
                f"save_pointers := {pointers}; save_selectors := {selectors}; save_mxcsr_mask := {mxcsr} |>")

    def masked_data(self, captured: bytes) -> bytes:
        compared = bytearray(captured[:len(self.data)])
        if self.save and self.save.layout in ("X87Fx32", "X87Fx64"):
            offsets = [5, *range(416, 464)]
            if self.save.layout == "X87Fx32":
                offsets.extend((14, 15, 22, 23))
            for slot in range(32, 160, 16):
                offsets.extend(range(slot + 10, slot + 16))
            for offset in offsets:
                index = _IMAGE_OFFSET + offset
                compared[index] = self.data[index]
        return bytes(compared)

    def check_arithmetic(self, captured: X87State) -> X87State:
        if self.arithmetic and self.arithmetic.name in ("fprem", "fprem1") and self.expected.fsw & 0x400:
            self.arithmetic.check_partial(captured.st[captured.top])
            registers = list(captured.st)
            registers[captured.top] = self.expected.st[self.expected.top]
            return replace(captured, st=tuple(registers))
        return captured


def _fixture(name: str, code: bytes, initial: X87State, expected: X87State, *,
             flags_mask: int = 0xFFFF, data: bytes = b"", observed: bytes | None = None,
             xmm: tuple[int, ...] = (0,) * 16, mxcsr: int = 0x1F80, fault: str | None = None,
             arithmetic: _Arithmetic | None = None, save: _SaveProfile | None = None,
             complete_one: bool = True, displacement: int = 0) -> Slice5Case:
    regs = [0] * 16
    regs[RDI], regs[RSP] = DATA_BASE + displacement, STACK_TOP
    case = ExecCase(name, code, regs, 0, data=data, single=complete_one,
                    x87=initial, x87_status_mask=flags_mask, expected_fault=fault)
    return Slice5Case(case, expected, data if observed is None else observed, xmm, mxcsr, arithmetic, save)


def _arithmetic_cases(record: str) -> list[Slice5Case]:
    rows = (_Arithmetic.parse(m.groups()) for line in record.splitlines()
            if (m := _ARITHMETIC_ROW.fullmatch(line)) and m[1] in _OPCODES)
    cases = []
    for row in rows:
        if row.name.startswith("fprem") and not row.fsw & 0x400:
            continue  # Complete remainders already have their own cases.
        initial = row.initial()
        mask = _TRIG_RESULT if row.name in ("fsin", "fcos", "fsincos", "fptan", "fprem", "fprem1") else _X87_RESULT
        if row.fsw & 0x400:
            mask &= ~0x200
        cases.append(_fixture(f"{row.name.upper()} {_word(row.x)}", bytes((0xD9, _OPCODES[row.name][0])),
                              initial, row.observed(initial), flags_mask=mask, arithmetic=row))
    return cases


@dataclass(frozen=True)
class _ImageRun:
    raw: str

    def image(self, name: str) -> bytes:
        match = re.search(rf"^{re.escape(name)} ([0-9a-f]+)$", self.raw, re.MULTILINE)
        assert match is not None, name
        return bytes.fromhex(match[1])

    def legacy(self, bits: int) -> "_ImageRun":
        return _ImageRun(self.raw.split(f"legacy operand-size={bits}\n", 1)[1])


def _fx_state(image: bytes) -> X87State:
    fcw, fsw, tags = struct.unpack_from("<HHB", image)
    top = (fsw >> 11) & 7
    stack = tuple(int.from_bytes(image[i:i + 10], "little") for i in range(32, 160, 16))
    return X87State(tuple(stack[(r - top) % 8] for r in range(8)), fcw, fsw, tags)


def _fx_vectors(image: bytes) -> tuple[int, ...]:
    return tuple(int.from_bytes(image[i:i + 16], "little") for i in range(160, 416, 16))


def _fx_mxcsr(image: bytes) -> int:
    return int.from_bytes(image[24:28], "little")


def _save_case(name: str, code: bytes, seed: bytes, expected: X87State, saved: bytes,
               layout: str, *, from_narrow: bool = False) -> Slice5Case:
    restore = bytes.fromhex("0fae0f" if from_narrow else "480fae0f")
    return _fixture(name, restore + code, X87State(), expected,
                    data=seed + b"\xA5" * len(saved), observed=seed + saved,
                    xmm=_fx_vectors(seed), mxcsr=_fx_mxcsr(seed),
                    save=_SaveProfile.from_images(layout, saved, seed, from_narrow=from_narrow),
                    complete_one=False)


def _fx_cases(run: _ImageRun, *, pending: bool) -> list[Slice5Case]:
    wide = run.image("fxrstor64 input")
    narrow = run.image("fxrstor input")
    expected = _fx_state(wide)
    cases = [
        _save_case("FXSAVE at TOP=3", bytes.fromhex("0fae8700020000"), wide, expected,
                   run.image("fxsave"), "X87Fx32"),
        _save_case("FXSAVE64 at TOP=3", bytes.fromhex("480fae8700020000"), wide, expected,
                   run.image("fxsave64"), "X87Fx64"),
        _save_case("FXRSTOR selectors read back in FNSTENV", bytes.fromhex("d9b700020000"),
                   narrow, replace(expected, fcw=expected.fcw | 0x3F, fsw=expected.fsw & ~0x8080),
                   run.image("fxrstor then fnstenv"), "X87Env32", from_narrow=True)
    ]
    # The FNSTENV above uses [rdi+512], the data window after the FX image.
    for name, opcode, image in (("FXRSTOR", "0fae0f", narrow), ("FXRSTOR64", "480fae0f", wide)):
        if pending:
            cases.append(_fixture(f"{name} loads #MF", bytes.fromhex(opcode + "9b"), X87State(),
                                  expected, data=image, fault="x87", complete_one=False))
        else:
            # Restore a different valid MXCSR and compare all sixteen XMM registers.
            changed = image[:24] + struct.pack("<I", 0x3FC0) + image[28:]
            cases.append(_fixture(f"{name} at TOP=3", bytes.fromhex(opcode), X87State(),
                                  expected, data=changed, xmm=_fx_vectors(changed), mxcsr=_fx_mxcsr(changed)))
    return cases


def _legacy_cases(run: _ImageRun, *, pending: bool) -> list[Slice5Case]:
    seed = run.image("fxrstor64 input")
    expected = _fx_state(seed)
    cases = []
    for bits, prefix, layout in ((16, "66", "X87Env16"), (32, "", "X87Env32")):
        legacy = run.legacy(bits)
        env, full = legacy.image("fnstenv"), legacy.image("fnsave")
        cases.append(_save_case(f"FNSTENV {bits}", bytes.fromhex(prefix + "d9b700020000"),
                                seed, replace(expected, fcw=expected.fcw | 0x3F, fsw=expected.fsw & ~0x8080),
                                env, layout))
        cases.append(_save_case(f"FNSAVE {bits}", bytes.fromhex(prefix + "ddb700020000"),
                                seed, X87State(expected.st), full, layout))
        for name, code, image, initial, after in (
            ("FLDENV", "d927", env, X87State((_ONE,) * 8), replace(expected, st=(_ONE,) * 8)),
            ("FRSTOR", "dd27", full, X87State(), expected),
        ):
            if pending:
                cases.append(_fixture(f"{name} {bits} loads #MF", bytes.fromhex(prefix + code + "9b"),
                                      initial, after, data=image, fault="x87", complete_one=False))
            else:
                cases.append(_fixture(f"{name} {bits} at TOP=3", bytes.fromhex(prefix + code),
                                      initial, after, data=image))
    return cases


def _fptan_special_cases() -> list[Slice5Case]:
    cases = []
    for label, operand, value, invalid in (
        ("QNaN", 0x7FFFC123456789ABCDEF, 0x7FFFC123456789ABCDEF, 0),
        ("SNaN", 0x7FFF8123456789ABCDEF, 0x7FFFC123456789ABCDEF, 1),
        ("positive infinity", 0x7FFF8000000000000000, _INDEFINITE, 1),
        ("negative infinity", 0xFFFF8000000000000000, _INDEFINITE, 1),
        ("unsupported", 0x40004000000000000000, _INDEFINITE, 1),
    ):
        initial = X87State((0,) * 7 + (operand,), fsw=0x3800, tags=0x80)
        expected = X87State((0,) * 6 + (value, value), fsw=0x3000 | invalid, tags=0xC0)
        cases.append(_fixture(f"FPTAN {label}", bytes.fromhex("d9f2"), initial, expected,
                              flags_mask=_TRIG_RESULT & ~0x200))
    return cases


def _bcd_cases() -> list[Slice5Case]:
    initial = X87State(fsw=3 << 11)
    zero = replace(initial, st=(0, 0, _SIGN, 0, 0, 0, 0, 0), fsw=2 << 11, tags=4)
    return [
        _fixture("FBLD preserves signed zero", bytes.fromhex("df27"), initial, zero,
                 flags_mask=_X87_RESULT, data=b"\0" * 9 + b"\x80"),
        _fixture("FBSTP rounds 2.5 to even", bytes.fromhex("df37"),
                 replace(zero, st=(0, 0, 0x4000A000000000000000, 0, 0, 0, 0, 0)),
                 replace(initial, st=(0, 0, 0x4000A000000000000000, 0, 0, 0, 0, 0), fsw=0x1820),
                 flags_mask=_X87_RESULT, data=b"\xA5" * 10, observed=b"\x02" + b"\0" * 9),
        _fixture("FXSAVE64 rejects an unaligned image", bytes.fromhex("480fae07"), initial, initial,
                 data=b"\xA5" * 512, fault="alignment", displacement=1),
    ]


def recorded_cases() -> tuple[tuple[str, list[Slice5Case]], ...]:
    profiles = []
    for vendor, filename in (("AuthenticAMD", "amd-epyc-7763-00a00f11.txt"),
                             ("GenuineIntel", "intel-xeon-8370c-000606a6.txt")):
        record = (_RECORDS / filename).read_text()
        masked, pending = record.split("images and conversions pending=0\n", 1)[1].split(
            "images and conversions pending=1\n", 1)
        cases = _arithmetic_cases(record) + _fptan_special_cases() + _bcd_cases()
        for raw, active in ((masked, False), (pending, True)):
            run = _ImageRun(raw)
            cases += _fx_cases(run, pending=active) + _legacy_cases(run, pending=active)
        profiles.append((vendor, cases))
    return tuple(profiles)
