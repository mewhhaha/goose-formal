"""Share the machine's memory among proofs that run at the same time.

Reservations estimate growth. The active lock preserves exclusivity
even when the number of usable slots changes between admissions.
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
# Units of 1,000,000 KiB to match the proof logs. Leave room for audits.
UNIT = 1_000_000 * 1024
SPARE = 3
USUAL = 3
# Short scripts whose elaborated books keep several GB of Bend live while
# BendTT runs. Release the official elaborator first, as for large scripts.
SEPARATE_KERNEL = {"cg_emit_in_span", "node_extra_index"}

# Reserve for whichever phases overlap. Compare the sampled process tree
# (`tree-kb`) with the largest single process (`peak-kb`), including BendTT.
LARGE = {
    "cg_branch": 10,
    "lin_clear_empties": 10,
    "lin_release_scope_claims": 10,
    "check_logical_apply": 10,
    "check_find_member": 10,
    "check_has_format_hooks": 9,
    "check_list_at": 9,
    "lex_skip_body": 9,
    "check_effect_remove": 6,
    "ci_emit_type_decls": 7,
    "operation_reject_if": 10,
    "cg_mark_regions": 10,
    "check_flow_set_full": 8,
    "check_logical_capture": 10,
    **dict.fromkeys("""
        cc_frame_size cc_root_component_size opt_kill_field_only opt_kill_mutable_arrays_only
        opt_kill_sym_only record_diagnostic warn warn_at cg_sp_call_fix cg_frame_tail_destination parse_rewind
        cg_sp_call_2 cg_sp_call_delete cg_copy_frame_prefix cg_bundled_host_param
        cg_owner_read_capacity cg_set_array_anchor
        cg_region_cursor_slot cg_region_publish_at
    """.split(), 8),
    **dict.fromkeys("""
        cc_relative_tail_struct cg_sp_load64 life_isl_clear_dec_tables life_set_contents life_set_live node_extra_index
    """.split(), 6),
    **dict.fromkeys("""
        cc_has_capture cc_inline_argument cc_scratch_reset cc_variable_prefix_frame cg_float_wrap_body cg_header_publish_body
        cc_tuple_channels cg_region_value
        cg_heap_expr_has_call_or_mut cg_prefix_mapping_body cg_resolver_body
        cg_sp_call_newnode cg_sp_dropnode cg_sp_slot_addr cg_ws_clear_pending life_body_or_globals life_depth_note
        check_flow_set life_isl_key_hash_i32 life_isl_key_hash_i64 life_list_rehash opt_kill_eq_mutable_only parse_next thread_queue_declaration ws_pack
    """.split(), 5),
    "lex_float_integer": 5,
    "source_spmd_find_file": 4,
    "life_class_slot": 4,
    "life_target_activation": 4,
    "driver_daemon_sock": 4,
    "life_prep_ev": 4,
    "life_mod_map_get": 4,
    "life_walk_set_has": 5,
    "lin_in_trusted": 5,
    "lin_real_fn": 5,
    "life_par_vis_mark": 4,
    "life_reads_rehash": 4,
    "life_summary_reserve": 5,
    "life_span_rehash": 5,
    "life_typed_rehash": 5,
    "life_root_relation": 4,
    "life_same_path": 7,
    "opt_add_bits": 4,
    "opt_mul_bits": 4,
    "cc_channel_target": 4,
    "cc_stage_leave": 4,
    "cc_helper_indirect": 5,
    "location_token": 4,
    "cc_export_c_type": 4,
    "cc_param": 6,
    "token_column": 6,
    "life_nearest_recursive_slow": 4,
    "life_nearest_recursive": 5,
    "ws_life_clear": 4,
    "watch_chk_end_build": 4,
    "watch_chk_save_replay_marks": 4,
    "life_isl_watch_clear": 4,
    "life_isl_can_decode_set": 8,
    "cg_ws_push_ext_line": 4,
    "life_set_refs": 5,
    "life_watch_can_decode_lsyms": 5,
    "life_isl_cmp_fn": 5,
    "life_isl_enc_root": 6,
    "ws_fn_is_eligible": 5,
    "cc_flat_relative_image": 8,
    "cc_bounded_relative_image": 8,
    "cc_flat_image_reference": 8,
    "life_class_frame": 4,
    "life_cycle_destination": 5,
    "cc_compiler_parallel_used": 4,
    "life_holds": 6,
    "format_token_location": 6,
    "cg_index_simple_local": 4,
    "cg_emit_in_span": 4,
    "cg_hoist_find": 4,
    "operation_variant_arm": 4,
    "cg_image_owner": 4,
    "check_names_storage": 4,
    "cg_sroa_has_padding": 4,
    "cg_message_bytes": 6,
    "cg_record_prefix": 5,
    "cg_byte_record_bound": 6,
    "cg_named_result": 4,
    "parse_accept": 7,
    "validation_c_nested_ref": 5,
    "wchk_add_mdep": 4,
}


def _mount_path(value):
    return Path(re.sub(r"\\([0-7]{3})", lambda m: chr(int(m[1], 8)), value))


def _constraints():
    """Yield visible (limit, usage) pairs, walking this process's memory hierarchy."""
    groups = {}
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        ident, controllers, group = line.split(":", 2)
        if "memory" in controllers.split(","):
            groups["cgroup"] = Path(group)
        elif ident == "0" and not controllers:
            groups["cgroup2"] = Path(group)
    if not groups:
        return
    kind = "cgroup" if "cgroup" in groups else "cgroup2"
    group = groups[kind]
    if not group.is_absolute() or ".." in group.parts:
        raise ValueError("unresolved cgroup")
    limit, usage = (("memory.max", "memory.current") if kind == "cgroup2"
                    else ("memory.limit_in_bytes", "memory.usage_in_bytes"))
    resolved = False
    for line in Path("/proc/self/mountinfo").read_text().splitlines():
        left, right = line.split(" - ", 1)
        fs, _, options = right.split()[:3]
        if fs != kind or (fs == "cgroup" and "memory" not in options.split(",")):
            continue
        root, mount = map(_mount_path, left.split()[3:5])
        if not group.is_relative_to(root):
            continue
        leaf = mount / group.relative_to(root)
        if not leaf.is_dir():
            continue
        resolved = True
        here = leaf
        while True:
            try:
                raw = (here / limit).read_text().strip()
            except FileNotFoundError:
                # The hierarchy root and nodes without the controller may lack the file.
                raw = "max"
            if raw != "max":
                yield int(raw), int((here / usage).read_text())
            if here == mount:
                break
            here = here.parent
    if not resolved:
        raise ValueError("unmapped cgroup")


def capacity():
    """Return physical ceiling and current headroom in bytes. Unknown means serialize."""
    try:
        info = Path("/proc/meminfo").read_text()
        fields = dict(re.findall(r"^(MemTotal|MemAvailable):\s+(\d+) kB$", info, re.M))
        total = int(fields["MemTotal"]) * 1024
        free = int(fields["MemAvailable"]) * 1024
        for limit, used in _constraints():
            total = min(total, limit)
            free = min(free, max(0, limit - used))
        return total, free
    except (OSError, KeyError, ValueError):
        return 0, 0


def budget():
    # Limit the prefix of available slots under pressure. This can count
    # resident work twice, deliberately favoring headroom over throughput.
    total, free = capacity()
    return max(1, min(total // UNIT - SPARE, free // UNIT - 1))


@contextmanager
def _queue(owner):
    with open(FOLDER / "next", "a") as queue:
        fcntl.flock(queue, fcntl.LOCK_EX)
        try:
            yield
        finally:
            # A fork during collection may still hold the open description.
            if os.getpid() == owner:
                fcntl.flock(queue, fcntl.LOCK_UN)


@contextmanager
def share(name, alone=False):
    """Serialize admission. Keep the queue lock out of the child process."""
    if int(os.environ.get("GOOXEDO_JOBS", "1")) <= 1:
        yield ()
        return
    FOLDER.mkdir(parents=True, exist_ok=True)
    owner = os.getpid()
    held = []
    try:
        with _queue(owner):
            total = budget()
            wanted = LARGE.get(name, USUAL)
            # Drain participating work before one oversized attempt.
            exclusive = alone or wanted >= total
            active = open(FOLDER / "active", "a")
            held.append(active)
            fcntl.flock(active, fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH)
            remaining = 0 if exclusive else wanted
            free = set(range(total)) if remaining else set()
            while remaining:
                for i in sorted(free):
                    part = open(FOLDER / f"{i}", "a")
                    try:
                        fcntl.flock(part, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except BlockingIOError:
                        part.close()
                    else:
                        held.append(part)
                        free.remove(i)
                        remaining -= 1
                        if not remaining:
                            break
                if remaining:
                    time.sleep(0.5)
        yield tuple(part.fileno() for part in held)
    finally:
        for part in reversed(held):
            if os.getpid() == owner:
                fcntl.flock(part, fcntl.LOCK_UN)
            part.close()


def run(command, *, cwd, env, pass_fds=()):
    """Run a command like subprocess.run, and return the size of its largest process in kilobytes too."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err, pass_fds=pass_fds)
        try:
            _, status, usage = os.wait4(process.pid, 0)
        except BaseException:
            process.kill()
            process.wait()
            raise
        process.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        return subprocess.CompletedProcess(command, process.returncode, out.read(), err.read()), usage.ru_maxrss
