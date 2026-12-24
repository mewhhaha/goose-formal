"""Help with every round of the current batch, without being told about new ones.

It reads the batch's status file, joins the gate of the commit named there,
and watches the file. When the commit changes, it stops the run and joins the
new one. Finished proofs are kept, so only the shard at hand starts again.

    python3 tools/follow_gate.py                 from any goose-formal checkout
    python3 tools/follow_gate.py --idle 180      wait three hours for a new round

The status file needs these two commands, each exactly once:

    git fetch BUNDLE BRANCH
    python3 tools/local_gate.py --commit SHA --base SHA --join

Every round runs its own version of tools/local_gate.py.
"""

import argparse
import fcntl
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

STATUS = Path("/mnt/project-files/batches/STATUS.md")
WORK = Path("/tmp/gooxedo-round")
GATE_LOCK = Path("/tmp/gooxedo-gate.lock")  # held by tools/local_gate.py while it runs
FETCH = re.compile(r"^\s*git fetch (/\S+\.bundle) ([\w./-]+)\s*$", re.M)
RUN = re.compile(r"^\s*python3 tools/local_gate\.py --commit ([0-9a-f]{40}) --base ([0-9a-f]{40}) --join\s*$", re.M)


def parse(text):
    """Return the bundle, branch, commit and base, or None unless each command is there once."""
    fetches, runs = FETCH.findall(text), RUN.findall(text)
    return (*fetches[0], *runs[0]) if len(fetches) == len(runs) == 1 else None


def current(status):
    try:
        return parse(status.read_text())
    except (OSError, UnicodeDecodeError):
        return None  # Being replaced by another machine.


def reserve(path):
    """Lock this file until the result is closed, or raise BlockingIOError."""
    lock = path.open("w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        lock.close()
        raise BlockingIOError(f"another process holds {path}") from None
    return lock


def checkout(repository, target, work, gate_lock=GATE_LOCK):
    """Check out the round's commit in a folder of its own."""
    bundle, branch, commit, base = target
    # A gate would refuse to start beside another one, and this round would be lost.
    reserve(gate_lock).close()
    git = lambda *args: subprocess.run(["git", "-C", repository, *args], check=True, stdout=subprocess.DEVNULL)
    # Leave FETCH_HEAD to whoever works in this repository.
    git("fetch", "-q", "--no-write-fetch-head", "origin", "main")
    git("fetch", "-q", "--no-write-fetch-head", bundle, branch)
    git("cat-file", "-e", f"{base}^{{commit}}")
    shutil.rmtree(work, ignore_errors=True)
    git("worktree", "prune")
    git("worktree", "add", "-q", "--detach", "--force", work, commit)


def stop(run):
    """The gate shares its finished proofs and releases its claim before it ends."""
    if run is not None and run.poll() is None:
        run.terminate()
        run.wait()


def follow(status, prepare, launch, poll=20, idle=90 * 60):
    """Join each new round until there has been nothing to do for `idle` seconds."""
    done, run, since = None, None, time.monotonic()
    try:
        while True:
            target = current(status)
            if target is not None and target != done:
                if run is not None and run.poll() is None:
                    print(f"The batch moved to {target[2][:8]}, so this round stops", flush=True)
                    stop(run)
                try:
                    prepare(target)
                except (OSError, subprocess.CalledProcessError) as error:
                    # The bundle may still be on its way, or another gate is running. Try again at the next look.
                    print(f"Can't join {target[2][:8]} yet: {error}", flush=True)
                    run = None
                else:
                    print(f"Joining {target[2]}", flush=True)
                    done, run = target, launch(target)
            if run is not None and run.poll() is None:
                since = time.monotonic()
            elif time.monotonic() - since > idle:
                print("No new round, so this machine stops helping", flush=True)
                return
            time.sleep(poll)
    finally:
        stop(run)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--status", type=Path, default=STATUS)
    parser.add_argument("--idle", type=float, default=90, metavar="MINUTES", help="stop after waiting this long")
    args = parser.parse_args()
    repository = subprocess.run(["git", "rev-parse", "--show-toplevel"], check=True, capture_output=True, text=True).stdout.strip()

    def launch(target):
        return subprocess.Popen([sys.executable, "tools/local_gate.py", "--commit", target[2], "--base", target[3], "--join"],
                                cwd=WORK)

    # Without this, ending the follower would leave its gate running.
    for number in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(number, lambda *_: sys.exit("Stopped"))
    try:
        lock = reserve(WORK.with_suffix(".lock"))
    except BlockingIOError:
        raise SystemExit("Another follower is running on this machine.") from None
    with lock:
        follow(args.status, lambda target: checkout(repository, target, WORK), launch, idle=args.idle * 60)


if __name__ == "__main__":
    main()
