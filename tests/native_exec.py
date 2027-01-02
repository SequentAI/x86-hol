"""Binary interface to the native execution harness."""

import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from enum import IntFlag
from hashlib import sha256
from pathlib import Path

from cases import (
    CODE_BASE,
    ENTRY,
    MXCSR_RESET,
    OUTCOME_MASK,
    STACK_BASE,
    STACK_TOP,
    AvxState,
    CpuFeature,
    ExecCase,
    EvexState,
    X87State,
)


PAGE = 4096
TIMEOUT = 60  # seconds for all native cases; each takes microseconds
PROT_BITS = {"r": 1, "w": 2, "x": 4}  # PROT_READ, PROT_WRITE, PROT_EXEC


@dataclass
class Outcome:
    fault: str | None  # a key of FAULTS
    data: bytes  # the DATA_SIZE bytes at DATA_BASE
    stack: bytes  # the STACK_WINDOW bytes at the top of the stack page
    rip: int = 0
    regs: tuple[int, ...] = ()
    xmm: tuple[int, ...] = ()
    flags: int = 0
    mxcsr: int = MXCSR_RESET
    avx: AvxState | None = None
    x87: X87State | None = None
    evex: EvexState | None = None
    x87_pointers: tuple[int, int, int] | None = None


def prot(permissions: str) -> int:
    return sum(PROT_BITS[c] for c in permissions)


def pages(case: ExecCase) -> tuple[bytes, bytes, bytes]:
    code = bytearray(b"\xcc" * PAGE)
    start = ENTRY - CODE_BASE
    code[start:start + len(case.code)] = case.code
    data = bytearray(PAGE)
    data[:len(case.data)] = case.data
    stack = bytearray(PAGE)
    stack[STACK_TOP - STACK_BASE:STACK_TOP - STACK_BASE + 8] = case.ret_addr.to_bytes(8, "little")
    return bytes(code), bytes(data), bytes(stack)


def frstor_image(x87: X87State) -> bytes:
    tags = sum(3 << (2 * r) for r in range(8) if not x87.tags & (1 << r))
    regs = b"".join(x87.st[(x87.top + i) % 8].to_bytes(10, "little") for i in range(8))
    return struct.pack("<7I", x87.fcw, x87.fsw, tags, 0, 0, 0, 0) + regs


def fxsave_x87(image: bytes) -> X87State:
    fcw, fsw, tags = struct.unpack_from("<HHB", image)
    top = (fsw >> 11) & 7
    registers = tuple(int.from_bytes(image[offset:offset + 10], "little")
                      for offset in range(32, 160, 16))
    return X87State(tuple(registers[(r - top) % 8] for r in range(8)), fcw, fsw, tags)


class NativeSetup(IntFlag):
    YMM = 1
    SEGMENTS = 2
    ZMM = 4


@dataclass(frozen=True)
class Skipped:
    missing: CpuFeature


@dataclass(frozen=True)
class NativeCpu:
    record: tuple[str, ...]
    available: CpuFeature
    vendor: str
    model: str
    PREFIXES = ("CPU vendor ", "CPU model ", "CPU features ", "CPUID ", "Native feature mask ")

    @property
    def signature(self) -> int:
        return int(self.record[3].split()[2], 16)

    @classmethod
    def parse(cls, lines: list[str]) -> "NativeCpu":
        if not all(line.startswith(key) for line, key in zip(lines, cls.PREFIXES, strict=True)):
            raise ValueError("invalid native CPU record")
        vendor = lines[0].removeprefix("CPU vendor ").strip()
        model = lines[1].removeprefix("CPU model ").strip()
        return cls(tuple(lines), CpuFeature(int(lines[-1].split()[-1], 16)), vendor, model)


@dataclass(frozen=True)
class NativeCapture:
    cpu: NativeCpu
    lines: tuple[str, ...]

    def require_outcomes(self, cases: list[ExecCase]) -> list[Outcome]:
        outcomes = []
        for case, line in zip(cases, self.lines, strict=True):
            outcome = parse_native_outcome(line)
            if isinstance(outcome, Skipped):
                raise SystemExit(f"{case.name}: missing native features {outcome.missing.name}")
            if outcome.fault is not None and outcome.fault.startswith("signal="):
                raise SystemExit(f"{case.name}: unexpected {outcome.fault}")
            outcomes.append(outcome)
        return outcomes


def native_setup(case: ExecCase) -> NativeSetup:
    if case.evex is not None:
        return NativeSetup.ZMM | NativeSetup.SEGMENTS
    if case.avx is None:
        return NativeSetup(0)
    return NativeSetup.YMM | (NativeSetup.SEGMENTS if case.setup_segments else NativeSetup(0))


def native_case_payload(case: ExecCase) -> bytes:
    code, data, stack = pages(case)
    avx = case.avx or AvxState()
    evex = case.evex
    low = case.xmm if evex is None else [value & ((1 << 128) - 1) for value in evex.zmm[:16]]
    ymmh = avx.ymmh if evex is None else tuple((value >> 128) & ((1 << 128) - 1) for value in evex.zmm[:16])
    payload = b"".join((
        code, data, stack,
        struct.pack("<16Q", *case.regs),
        struct.pack("<QQII", case.flags, case.entry, prot(case.data_prot), prot(case.stack_prot)),
        b"".join(x.to_bytes(16, "little") for x in low),
        struct.pack("<II", case.mxcsr, case.required_features),
        b"".join(x.to_bytes(16, "little") for x in ymmh),
        struct.pack("<QQ", avx.fs_base, avx.gs_base),
        frstor_image(case.x87 or X87State()),
        struct.pack("<IQ", case.x87 is not None, native_setup(case)),
    ))
    if evex is None:
        return payload
    return payload + b"".join((
        *((value >> 256).to_bytes(32, "little") for value in evex.zmm[:16]),
        *(value.to_bytes(64, "little") for value in evex.zmm[16:]),
        struct.pack("<8Q", *evex.masks),
    ))


def native_binding(cpu: NativeCpu, case: ExecCase, line: str) -> str:
    # The packed code page alone cannot distinguish trailing INT3 bytes from fill.
    fields = struct.pack("<IIII", len(case.code), OUTCOME_MASK & ~case.undefined,
                         len(case.data), case.stack_watch)
    digest = sha256(("\n".join(cpu.record) + "\n").encode())
    digest.update(native_case_payload(case))
    digest.update(fields)
    digest.update(line.encode())
    return digest.hexdigest()


def _evex_outcome(line: str) -> Outcome:
    _, fault, rip, *words = line.split()
    if len(words) != 25:
        raise ValueError("invalid EVEX outcome field count")
    gprs = tuple(int(word, 16) for word in words[:16])
    flags = int(words[16], 16)
    vectors, masks = bytes.fromhex(words[17]), bytes.fromhex(words[18])
    fs, gs, mxcsr = (int(word, 16) for word in words[19:22])
    x87, data, stack = (bytes.fromhex(word) for word in words[22:])
    if (len(vectors), len(masks), len(x87), len(data), len(stack)) != (2048, 64, 160, PAGE, PAGE):
        raise ValueError("invalid EVEX outcome field size")
    if fault not in {"-", "fetch", "load", "store", "divide", "alignment", "unsupported", "simd", "x87"}:
        raise ValueError(f"invalid EVEX fault: {fault}")
    zmm = tuple(int.from_bytes(vectors[i:i + 64], "little") for i in range(0, len(vectors), 64))
    ymmh = tuple((value >> 128) & ((1 << 128) - 1) for value in zmm[:16])
    return Outcome(None if fault == "-" else fault, data, stack, int(rip, 16), gprs,
                   tuple(value & ((1 << 128) - 1) for value in zmm[:16]), flags, mxcsr,
                   AvxState(ymmh, fs, gs), fxsave_x87(x87),
                   EvexState(zmm, struct.unpack("<8Q", masks)),
                   struct.unpack_from("<HQQ", x87, 6))


def parse_native_outcome(line: str) -> Outcome | Skipped:
    if line.startswith("evex "):
        return _evex_outcome(line)
    if line.startswith("skip "):
        return Skipped(CpuFeature(int(line.removeprefix("skip "), 16)))
    result, separator, suffix = line.partition(" x87-state ")
    x87 = None
    fault_rip = 0
    if separator:
        rip_text, image = suffix.split()
        x87 = fxsave_x87(bytes.fromhex(image))
        fault_rip = int(rip_text, 16)
    words = result.split()
    data, stack = bytes.fromhex(words[-2]), bytes.fromhex(words[-1])
    mxcsr = int(words[-3], 16)
    if words[0] == "fault":
        return Outcome(words[1], data, stack, rip=fault_rip, mxcsr=mxcsr, x87=x87)
    if words[0] != "reached" or len(words) not in (38, 56):
        raise ValueError(f"invalid native outcome: {line}")
    values = [int(w, 16) for w in words[1:-3]]
    avx = AvxState(tuple(values[34:50]), values[50], values[51]) if len(values) > 34 else None
    return Outcome(None, data, stack, values[0], tuple(values[1:17]),
                   tuple(values[18:34]), values[17], mxcsr, avx, x87)


def run_native(cases: list[ExecCase], cc: str, *, force_evex_unavailable: bool = False) -> NativeCapture:
    harness = Path(__file__).resolve().parent / "native_harness.c"
    with tempfile.TemporaryDirectory(prefix="x86-native-") as temporary:
        binary = Path(temporary) / "native_harness"
        subprocess.run([cc, "-O1", "-fstack-protector-strong", "-o", str(binary), str(harness)], check=True)
        command = [str(binary)]
        if force_evex_unavailable:
            command.append("--force-evex-unavailable")
        try:
            result = subprocess.run(command, input=b"".join(map(native_case_payload, cases)),
                                    capture_output=True, timeout=TIMEOUT)
        except subprocess.TimeoutExpired as error:
            stalled = cases[(error.stdout or b"").count(b"\n")]
            raise SystemExit(f"{stalled.name}: no int3 or fault within {TIMEOUT} s") from None
    diagnostics = result.stderr.decode()
    sys.stderr.write(diagnostics)
    result.check_returncode()
    lines = tuple(result.stdout.decode().splitlines())
    if len(lines) != len(cases):
        raise SystemExit(f"harness reported {len(lines)} outcomes for {len(cases)} cases")
    cpu = NativeCpu.parse([line for line in diagnostics.splitlines() if line.startswith(NativeCpu.PREFIXES)])
    return NativeCapture(cpu, lines)
