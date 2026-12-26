"""Bend's computational terms of a folder, kept for the next search.

Bend checks the machine model again for every export, which takes longer than
most searches. The terms only guide the search. Bend and BendTT still check
the whole proof that it writes, so a wrong copy can't prove anything.
"""

from functools import lru_cache
import hashlib
import os
from pathlib import Path
import shutil
import tempfile
import zlib

from tools import memory

STORE = Path(__file__).resolve().parent / "build" / "exports"
# About a megabyte each: all planned functions for two states of the shared modules.
KEPT = 1500


@lru_cache
def identity(path, size, time):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def key(bend, folder):
    tool = Path(shutil.which(bend) or bend).resolve()
    stat = tool.stat()
    found = hashlib.sha256(f"{tool}\0{identity(tool, stat.st_size, stat.st_mtime_ns)}\n".encode())
    for path in sorted(folder.glob("*.bend")):
        found.update(f"{path.name}\0{hashlib.sha256(path.read_bytes()).hexdigest()}\n".encode())
    return found.hexdigest()


def keep(path, text):
    """Write a copy in one step, and drop the ones that were not used for longest."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix=".new", delete=False) as file:
        file.write(zlib.compress(text.encode(), 1))
    os.replace(file.name, path)
    copies = list(path.parent.glob("*.z"))
    if len(copies) > KEPT:
        for old in sorted(copies, key=lambda p: p.stat().st_mtime)[:KEPT // 10]:
            old.unlink(missing_ok=True)


def exported(bend, run, folder):
    """The terms of Inspect.bend in this folder."""
    saved = STORE / f"{key(bend, folder)}.z"
    try:
        text = zlib.decompress(saved.read_bytes()).decode()
        os.utime(saved)
        return text
    except (OSError, zlib.error):
        pass
    with memory.share("Inspect"):
        run(bend, "Inspect.bend", "-o", "Inspect.bendtt", cwd=folder)
    text = (folder / "Inspect.bendtt").read_text()
    try:
        keep(saved, text)
    except OSError:
        pass  # A full or read-only disk only costs time.
    return text
