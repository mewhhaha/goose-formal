"""Invoke the same extractor in the proof driver and its direct fixtures."""

import os
from pathlib import Path
import platform

BUILD = Path(__file__).resolve().parents[1] / "build"
# Goosew to Wasm to wtime-aot where its pinned releases run, Clang elsewhere.
DEFAULT = "wtime" if (platform.system(), platform.machine()) == ("Linux", "x86_64") else "clang"


def selected():
    return os.environ.get("GOOXEDO_EXTRACTOR", DEFAULT)


def command(size):
    backend = selected()
    if backend == "clang":
        return [BUILD / "extract"]
    if backend == "wtime":
        # The standalone host charges stdin against its output limit.
        # Bound it to this checked input and delimit all guest arguments.
        return [BUILD / "extract-wtime", "--output-limit", str(size), "--"]
    raise ValueError("GOOXEDO_EXTRACTOR must be clang or wtime")
