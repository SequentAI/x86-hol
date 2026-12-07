"""Report Linux memory high-water marks for a hosted holbuild command."""

import re
import subprocess
import sys
import time
from pathlib import Path

_THEORY = re.compile(r'HolbuildRuntime\.export_theory_if_needed "[^"\n]*/(\w+Theory)\.sig"')
_PROC = Path("/proc")


def _memory_kib(path: Path, field: str) -> int | None:
    try:
        with path.open() as values:
            for line in values:
                if line.startswith(field):
                    return int(line.split()[1])
    except (FileNotFoundError, PermissionError, ProcessLookupError):
        pass
    return None


def _sample_theories(stage: Path, peaks: dict[str, int]) -> None:
    for process in _PROC.iterdir():
        if not process.name.isdecimal():
            continue
        try:
            cwd = (process / "cwd").readlink()
            if not cwd.is_relative_to(stage):
                continue
            if b"holbuild-export-theory.sml" not in (process / "cmdline").read_bytes().split(b"\0"):
                continue
            exporter = (cwd / "holbuild-export-theory.sml").read_text()
        except (FileNotFoundError, PermissionError, ProcessLookupError):
            continue
        match = _THEORY.search(exporter)
        if match is None:
            continue
        sampled = _memory_kib(process / "status", "VmHWM:")
        exported = _memory_kib(cwd / "holbuild-peak-rss.txt", "VmHWM:")
        peak = max(sampled or 0, exported or 0)
        if peak:
            theory = match[1]
            peaks[theory] = max(peaks.get(theory, 0), peak)


def main(command: list[str]) -> int:
    build_dir = Path(".holbuild").resolve()
    logs = build_dir / "logs/current/x86-hol"
    started = time.time_ns()
    low = _memory_kib(_PROC / "meminfo", "MemAvailable:")
    assert low is not None, "Linux MemAvailable is required"
    driver = 0
    peaks: dict[str, int] = {}
    with subprocess.Popen(command) as process:
        while True:
            _sample_theories(build_dir / "stage", peaks)
            available = _memory_kib(_PROC / "meminfo", "MemAvailable:")
            if available is not None:
                low = min(low, available)
            driver = max(driver, _memory_kib(_PROC / str(process.pid) / "status", "VmHWM:") or 0)
            try:
                status = process.wait(timeout=0.1)
                break
            except subprocess.TimeoutExpired:
                continue

    for theory, peak in sorted(peaks.items()):
        print(f"{theory}: peak sampled RSS {peak / 1024:.1f} MiB")
    print(f"holbuild driver: peak sampled RSS {driver / 1024:.1f} MiB")
    print(f"Runner: lowest sampled MemAvailable {low / 1024:.1f} MiB")
    built = {log.parent.name for log in logs.glob("*/build.log") if log.stat().st_mtime_ns >= started}
    missing = sorted(built - peaks.keys())
    if missing:
        print(f"No memory sample for: {', '.join(missing)}")
    if status < 0:
        return 128 - status
    return status or int(bool(missing))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
