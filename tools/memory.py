"""Share the machine's memory among proofs that run at the same time.

Most proofs need 2 to 3 GB, a few need 4 to 10, and those grow for minutes.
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
USUAL = 3
# Gigabytes of Bend and BendTT together. The job logs give the largest process
# of each proof as `peak-kb`, and BendTT needs up to 2 more beside it.
LARGE = {
    "cg_branch": 10,
    "operation_reject_if": 10,
    **dict.fromkeys("""
        cc_frame_size cc_root_component_size opt_kill_field_only opt_kill_mutable_arrays_only
        opt_kill_sym_only record_diagnostic warn_at
    """.split(), 8),
    **dict.fromkeys("""
        cc_relative_tail_struct cg_sp_load64 life_isl_clear_dec_tables life_set_live node_extra_index
    """.split(), 6),
    **dict.fromkeys("""
        cc_has_capture cc_scratch_reset cc_variable_prefix_frame cg_float_wrap_body cg_header_publish_body
        cg_heap_expr_has_call_or_mut cg_mark_regions cg_prefix_mapping_body cg_resolver_body
        cg_sp_call_newnode cg_sp_dropnode cg_ws_clear_pending life_body_or_globals life_depth_note
        life_isl_key_hash_i32 life_isl_key_hash_i64 opt_kill_eq_mutable_only parse_accept
    """.split(), 5),
    "life_par_vis_mark": 4,
    "parse_next": 4,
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
            fcntl.flock(part, fcntl.LOCK_UN)  # Also for a process forked meanwhile.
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
