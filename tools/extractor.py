"""Invoke the same extractor in the proof driver and its direct fixtures."""

import os
from pathlib import Path

BUILD = Path(__file__).resolve().parents[1] / "build"


def command(size):
    backend = os.environ.get("GOOXEDO_EXTRACTOR", "clang")
    if backend == "clang":
        return [BUILD / "extract"]
    if backend == "wtime":
        # The standalone host charges stdin against its output limit.
        # Bound it to this checked input and delimit all guest arguments.
        return [BUILD / "extract-wtime", "--output-limit", str(size), "--"]
    raise ValueError("GOOXEDO_EXTRACTOR must be clang or wtime")
