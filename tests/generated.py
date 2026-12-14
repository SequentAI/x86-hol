"""Compare generated HOL sources with committed bytes."""

from difflib import unified_diff
from itertools import islice
from pathlib import Path

__all__ = ["check_generated"]


def check_generated(path: Path, source: str, backend: str) -> None:
    committed = path.read_bytes()
    expected = source.encode()
    if committed == expected:
        return

    mismatch = f"{path.name} differs from {backend} output"
    if committed.splitlines() == expected.splitlines():
        raise SystemExit(f"{mismatch} only in line endings or the final newline")

    diff = unified_diff(
        committed.decode(errors="replace").splitlines(),
        source.splitlines(),
        fromfile=path.name,
        tofile=backend,
        lineterm="",
    )
    raise SystemExit("\n".join(islice(diff, 30)) or mismatch)
