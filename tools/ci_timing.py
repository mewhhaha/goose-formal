"""Measure an existing CI stage without recording its arguments or input."""

from collections import Counter
from contextlib import contextmanager
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time


def note(line):
    """Add one line to a job's log, in a single short write."""
    if os.environ.get("GOOXEDO_TIMING"):
        try:
            os.write(2, f"{line}\n".encode())
        except OSError:
            pass


@contextmanager
def phase(name, *, proof=None, case=None):
    """Record one short append per worker, even if an expected rejection occurs."""
    output = os.environ.get("GOOXEDO_TIMING")
    if not output or not name:
        yield
        return
    start = time.monotonic_ns()
    if proof is not None:
        wall = time.time_ns()
    try:
        yield
    finally:
        elapsed = time.monotonic_ns() - start
        try:
            # trusted/record.py writes the book immediately before execing
            # BendTT. Approximate the split without wrapping the kernel.
            line = f"{name} {elapsed}\n"
            if proof is not None and proof.is_file():
                split = proof.stat().st_mtime_ns - wall
                if 0 <= split <= elapsed:
                    line = f"elaboration {split}\nkernel {elapsed - split}\n"
            with open(output, "ab", buffering=0) as stream:
                stream.write(line.encode("ascii"))
            # Emit each case ID in one short write without counting its time twice.
            if case and re.fullmatch(r"[a-zA-Z0-9_]{1,96}:[a-zA-Z0-9_]{1,96}", case):
                os.write(2, f"case-ns {name} {case} {elapsed}\n".encode("ascii"))
        except OSError:
            # Timing failures must never replace a proof error or its verdict.
            pass


def lowest_memory(stop, found):
    """Note the least memory that was available, so that a machine near its limit shows."""
    while not stop.wait(2):
        try:
            text = Path("/proc/meminfo").read_text()
        except OSError:
            return
        if match := re.search(r"^MemAvailable:\s+(\d+) kB$", text, re.M):
            found.append(min([int(match[1]), *found[-1:]]))


def main(stage, *command):
    import resource

    if not command or not re.fullmatch(r"[a-z][a-z0-9-]*", stage):
        raise SystemExit("usage: ci_timing.py stage-name command [args ...]")
    totals = Counter()
    with tempfile.NamedTemporaryFile() as data:
        start = time.monotonic()
        stop, least = threading.Event(), []
        threading.Thread(target=lowest_memory, args=(stop, least), daemon=True).start()
        result = subprocess.run(command, env=dict(os.environ, GOOXEDO_TIMING=data.name))
        stop.set()
        elapsed = time.monotonic() - start
        # On Linux this is the highest individual process RSS in the command.
        rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        for line in data:
            match = re.fullmatch(rb"([a-z][a-z0-9-]{0,47}) ([0-9]{1,20})\n", line)
            if match:
                totals[match[1].decode()] += int(match[2])
    report = f"{stage} took {elapsed:.3f} s wall, peak process RSS {rss} KiB."
    if least:
        report += f" Least available memory {least[-1]} KiB."
    if totals:
        report += " Overlapping worker seconds (approximate Bend split) " + ", ".join(
            f"{name} {ns / 1e9:.3f}" for name, ns in sorted(totals.items()))
    print(report, file=sys.stderr)
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(summary, "a") as stream:
            print(f"- {report}", file=stream)
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
