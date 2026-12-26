"""Share the machine's memory among proofs that run at the same time.

Most proofs need at most 2 GB, a few need 3 to 8, and those grow for minutes.
Free memory at the start of a proof says little about them, so each takes its
known size from a common budget first. Four large ones at once took a 16 GB
runner down, together with the proofs that had already passed.
"""

from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

FOLDER = Path(__file__).resolve().parents[1] / "build" / "memory"
# Gigabytes that stay free for the workers, which audit proofs in Python.
SPARE = 3
USUAL = 2
# Gigabytes of Bend and BendTT together, from the peaks in the job logs.
LARGE = {
    "record_diagnostic": 8, "node_extra_index": 8,
    **dict.fromkeys((
        "life_set_live", "cc_frame_size", "cc_root_component_size", "cg_resolver_body", "cg_wire_advance",
        "opt_has_len_min_raw", "cg_float_wrap_body", "cc_relative_tail_struct", "warn_at", "cg_sp_dropnode",
        "cc_place_type", "cg_prefix_mapping_body", "cc_undef", "cg_header_publish_body", "life_fpw_field_ord",
        "cc_ref_start", "cc_stage_kind", "cache_sp_bytes"), 5),
    **dict.fromkeys((
        "cc_variable_prefix_frame", "cc_array_value_ref", "life_holds_walk", "check_float_literal_tree",
        "opt_len_target_into", "cc_needs_clone", "cg_frame_address", "cc_type", "life_holds_scan",
        "check_resolve_component", "cc_region_argument", "parse_find_ns_alias", "cc_alias_symbol"), 3),
}


def budget():
    """Gigabytes for proofs, or None where the size of the machine is unknown."""
    try:
        found = re.search(r"^MemTotal:\s+(\d+) kB$", Path("/proc/meminfo").read_text(), re.M)
    except OSError:
        return None
    return max(1, round(int(found[1]) / 1e6) - SPARE) if found else None


@contextmanager
def share(name, alone=False):
    """Hold the memory of a proof while it runs. A proof larger than the budget takes all of it."""
    total = budget() if int(os.environ.get("GOOXEDO_JOBS", "1")) > 1 else None
    if total is None:
        yield
        return
    wanted = total if alone else min(total, LARGE.get(name, USUAL))
    FOLDER.mkdir(parents=True, exist_ok=True)
    held = []
    try:
        # One proof at a time collects its share, so a large one gets its turn.
        # The system drops all locks when their process ends, however it ends.
        with open(FOLDER / "next", "a") as queue:
            fcntl.flock(queue, fcntl.LOCK_EX)
            free = set(range(total))
            while len(held) < wanted:
                for i in sorted(free):
                    if len(held) == wanted:
                        break
                    part = open(FOLDER / f"{i}", "a")
                    try:
                        fcntl.flock(part, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except BlockingIOError:
                        part.close()
                    else:
                        held.append(part)
                        free.remove(i)
                if len(held) < wanted:
                    time.sleep(0.5)
        yield
    finally:
        for part in held:
            part.close()


def run(command, *, cwd, env):
    """Run a command like subprocess.run, and return the size of its largest process in kilobytes too."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err)
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        return subprocess.CompletedProcess(command, process.returncode, out.read(), err.read()), usage.ru_maxrss
