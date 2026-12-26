"""Start a proof beside others only while the machine has memory left for it.

Most proofs need 1.5 GB, a few need 3 to 7. Four of the large ones at once
take a 16 GB machine down, together with the proofs that already passed.
"""

from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import re
import time

FOLDER = Path(__file__).resolve().parents[1] / "build" / "memory"
# What must be available for the next proof, and how long one takes to show its size.
NEEDED = 5_000_000_000
SETTLED = 15


def available():
    """Bytes that new programs can use without swapping, or None if unknown."""
    try:
        found = re.search(r"^MemAvailable:\s+(\d+) kB$", Path("/proc/meminfo").read_text(), re.M)
    except OSError:
        return None
    return int(found[1]) * 1024 if found else None


@contextmanager
def turn(alone=False):
    """Hold a place among the running proofs. A lone proof may always start."""
    if int(os.environ.get("GOOXEDO_JOBS", "1")) < 2 or available() is None:
        yield
        return
    FOLDER.mkdir(parents=True, exist_ok=True)
    # The system drops both locks when their process ends, however it ends.
    with open(FOLDER / "running", "a") as running:
        with open(FOLDER / "next", "a") as queue:
            fcntl.flock(queue, fcntl.LOCK_EX)
            while True:
                try:
                    fcntl.flock(running, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    pass
                left = available()
                settled = time.time() - os.fstat(queue.fileno()).st_mtime >= SETTLED
                if not alone and (left >= 2 * NEEDED or left >= NEEDED and settled):
                    break
                time.sleep(1)
            if not alone:
                fcntl.flock(running, fcntl.LOCK_SH)
            os.utime(queue.fileno())
        yield
