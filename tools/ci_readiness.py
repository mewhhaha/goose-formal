"""Measure the concurrent readiness builds in one Linux session."""

import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time


def sampled_rss(session):
    """Sum resident pages once per process. Shared pages can count more than once."""
    pages = count = 0
    try:
        pids = os.listdir("/proc")
    except OSError:
        return 0, 0
    for pid in pids:
        if not pid.isdigit():
            continue
        try:
            # Skip the entire parenthesized command, then read fields 6 and 24.
            fields = Path("/proc", pid, "stat").read_bytes().rsplit(b") ", 1)[1].split()
            if int(fields[3]) == session:
                pages += int(fields[21])
                count += 1
        except (OSError, IndexError, ValueError):
            # A process can disappear during the scan.
            continue
    return pages * (os.sysconf("SC_PAGE_SIZE") // 1024), count


def send_group(pid, signum):
    try:
        os.killpg(pid, signum)
    except ProcessLookupError:
        pass


def main():
    cancelled = None

    def cancel(signum, frame):
        nonlocal cancelled
        cancelled = signum

    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, cancel)

    samples = peak = processes = 0
    start = time.monotonic()
    with subprocess.Popen(["bash", "tools/ci_bootstrap.sh"], start_new_session=True) as child:
        try:
            while not cancelled and child.poll() is None:
                rss, count = sampled_rss(child.pid)
                if count:
                    samples += 1
                    peak = max(peak, rss)
                    processes = max(processes, count)
                try:
                    child.wait(timeout=0.05)
                except subprocess.TimeoutExpired:
                    pass
        finally:
            # Forward cancellation to the group. Some background builds
            # ignore SIGINT and may outlive the shell.
            if cancelled or child.returncode is None:
                send_group(child.pid, cancelled or signal.SIGTERM)
                try:
                    child.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    pass
                send_group(child.pid, signal.SIGKILL)

    elapsed = time.monotonic() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    report = (f"Readiness bootstrap wall={elapsed:.3f}s user={usage.ru_utime:.3f}s "
              f"system={usage.ru_stime:.3f}s cpu={usage.ru_utime + usage.ru_stime:.3f}s "
              f"largest_process={usage.ru_maxrss}KiB sampled_tree_peak={peak}KiB "
              f"samples={samples} max_concurrent_processes={processes}")
    try:
        print(report, file=sys.stderr)
        if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(summary, "a") as stream:
                print(f"- {report}", file=stream)
    except OSError:
        # A diagnostic must never replace the bootstrap status.
        pass
    if cancelled:
        return 128 + cancelled
    return child.returncode if child.returncode >= 0 else 128 - child.returncode


if __name__ == "__main__":
    sys.exit(main())
