"""Measure an existing CI stage without recording its arguments or input."""

from collections import Counter
from contextlib import contextmanager, nullcontext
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


def process_tree(proc):
    """Snapshot parent relationships and RSS in KiB. Processes can exit mid-read."""
    children, rss = {}, {}
    try:
        for folder in proc.iterdir():
            if not folder.name.isdecimal():
                continue
            try:
                status = (folder / "status").read_text(errors="replace")
            except OSError:
                continue
            pid = int(folder.name)
            if parent := re.search(r"^PPid:\s+(\d+)$", status, re.M):
                children.setdefault(int(parent[1]), set()).add(pid)
            if size := re.search(r"^VmRSS:\s+(\d+) kB$", status, re.M):
                rss[pid] = int(size[1])
    except OSError:
        pass
    return children, rss


def tree_rss(children, rss, root):
    pending, seen = {root}, set()
    while pending:
        pid = pending.pop()
        seen.add(pid)
        pending.update(children.get(pid, set()) - seen)
    return sum(rss.get(pid, 0) for pid in seen)


def proof_rss(proc, worker, task, existing):
    children, rss = process_tree(proc)
    roots = children.get(worker, set()) - existing
    if task is not None:
        try:
            roots.intersection_update(map(int, task.read_text().split()))
        except (OSError, ValueError):
            return 0
    elif threading.active_count() != 2:  # Worker and this sampler.
        return 0
    return tree_rss(children, rss, roots.pop()) if len(roots) == 1 else 0


@contextmanager
def observe_proof(stage, case):
    """Sample one checker and its descendants, never summing separate peaks."""
    from tools import memory

    proc = Path("/proc")
    worker = os.getpid()
    task = proc / str(worker) / "task" / str(threading.get_native_id()) / "children"
    # Without per-thread child lists, only a lone worker can identify its proof.
    try:
        existing = set(map(int, task.read_text().split()))
    except (OSError, ValueError):
        if threading.active_count() != 1:
            yield
            return
        task = None
        existing = process_tree(proc)[0].get(worker, set())
    stop = threading.Event()
    peak = 0

    def sample():
        nonlocal peak
        while not stop.wait(0.5):
            peak = max(peak, proof_rss(proc, worker, task, existing))

    sampler = threading.Thread(target=sample, daemon=True)
    try:
        sampler.start()
    except RuntimeError:
        # A shortage of threads must not prevent a proof.
        yield
        return
    try:
        yield
    finally:
        stop.set()
        sampler.join()
        if peak:
            # A sample can miss brief peaks and count shared pages twice.
            # Use this only to flag estimates for review.
            name = case.removeprefix("proof:")
            estimate = memory.LARGE.get(name, memory.USUAL) * 1_000_000
            label = f"bendtt:{name}" if stage == "bendtt" else case
            note(f"tree-kb {label} {peak}")
            if peak > estimate:
                note(f"over-share-kb {label} {peak} estimate {estimate}")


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
    observe = name in ("bend", "bendtt") and case and case.startswith("proof:") and sys.platform == "linux"
    try:
        with observe_proof(name, case) if observe else nullcontext():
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
