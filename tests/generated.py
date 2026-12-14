"""Compare generated HOL sources with committed bytes."""

from difflib import unified_diff
from itertools import islice
from pathlib import Path

__all__ = ["check_generated"]


def check_generated(path: Path, source: str, backend: str) -> None:
    committed = path.read_bytes()
    if committed != source.encode():
        diff = unified_diff(
            committed.decode(errors="replace").splitlines(),
            source.splitlines(),
            fromfile=path.name,
            tofile=backend,
            lineterm="",
        )
        raise SystemExit("\n".join(islice(diff, 30)) or f"{path.name} differs from {backend} output")
