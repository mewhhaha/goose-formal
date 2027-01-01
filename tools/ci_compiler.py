"""Partition only the independent member work of the hosted compiler check."""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import json
import multiprocessing
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace

from tools import ci_members, ci_memo, ci_timing, manifest, workers
from trusted import modulecheck
from trusted.contracts import unique_keys
from trusted.kernel import digest


ROOT = Path(__file__).resolve().parents[1]
GOOSE = ROOT.parent / "goose-to-wasm"
BUILD = ROOT / "build"
cli = SimpleNamespace(**runpy.run_path(str(ROOT / "gooxedo")))
# A PR or a push has fast proof servers, so most of a small job would be its
# setup. The nightly run needs more machines. Each part of the proofs has
# this many parts of runtime checks.
SHARDS, EXAMPLES = (3, 2) if os.environ.get("CI_JOBS") == "few" else (12, 1)

# Coarse scheduling hints, never proof inputs. For longer jobs use the
# per-function Bend timings, independent of receipt order. Most very
# slow proofs take at least five minutes. Two new writers also keep the
# kernel busy on multi-megabyte scripts. Unknown names take the base cost.
VERY_SLOW = {
    "lin_clear_empties", "lin_release_scope_claims", "check_logical_apply",
    "check_find_member",
    "cc_array_value_ref", "cc_frame_size", "cc_relative_tail_struct", "cc_root_component_size",
    "ci_emit_type_decls", "cg_bundled_host_param", "cg_resolver_body", "cg_sp_dropnode", "life_holds_walk", "life_set_live", "node_extra_index",
    "validation_c_nested_ref",
    "cg_mark_regions", "cg_sp_load64", "check_effect_remove", "life_mod_map_get", "life_walk_set_has",
    "lex_float_integer", "token_column", "cc_export_c_type", "cc_param", "parse_deprecated",
    "source_spmd_find_file",
    "life_class_slot", "life_summary_reserve", "life_target_activation", "check_list_at",
    "check_logical_capture",
    "parse_defer_body",
}
SLOW = {
    "cc_emit_simple_while_leaf", "check_name_literal", "check_nonnegative_set", "check_push_function", "coro_path_pop",
    "cg_scale_index", "cg_const_integer", "wa_const", "wa_add", "wc_load", "wc_store",
    "wb_i32", "wb_i64", "cg_slot_size", "cc_image_type", "cc_variable_enum_image",
    "cc_size_class", "cg_byte_record", "opt_key_unsigned_raw", "cg_borrowed_sequence",
    "parse_find_ns_alias", "life_fpw_hash_type", "cc_fixed_storage", "cc_stage_kind", "cc_relative_fields",
    "cg_allocator_body", "cg_float_wrap_body", "cg_header_publish_body", "cg_prefix_mapping_body",
    "cache_sp_bytes", "cc_place_type", "cc_ref_start", "cc_ref_temp", "cc_region_width", "cc_set",
    "cc_undef", "cc_variable_prefix_frame", "cg_frame_address", "cg_sp_call_newnode", "cg_wire_advance",
    "check_resolve_component", "format_token_location", "life_fpw_field_ord", "opt_has_len_min_raw",
    "lin_in_trusted", "lin_real_fn",
    "driver_daemon_sock",
    "life_prep_ev",
    "opt_add_bits", "opt_mul_bits", "opt_len_target_into", "record_diagnostic", "warn_at", "cg_sp_slot_addr", "ws_pack", "wchk_add_mdep",
}
MEDIUM = {
    "guide_section_idioms", "cg_get", "cg_save", "cg_tee", "cg_ws_pack_hflags", "ws_store",
    "wb_u", "same_name", "operation_array_operand", "operation_field_operand", "cache_sp_i64",
    "cache_sp_u8", "cg_terminal", "cg_record_initializer", "cg_hoist_array_types_disjoint",
    "cg_value_array_receiver", "life_root_class", "cc_number", "cc_u64",
}
IDENTITY = ("format", "tree", "complete", "source", "sources_sha256", "ir_sha256", "flags", "optimization",
            "wasm", "wasm_sha256", "goosew", "extractor_sha256", "bend", "bendtt")
# Seconds of a runtime check in a PR run whose proofs are new. The others take less than 10.
RUNTIME_SECONDS = {
    "cg_record_image": 400, "cg_byte_record": 300, "cc_flat_relative_image": 250, "life_summary_reserve": 160,
    "node_extra_index": 130, "cg_heap_expr_mentions_sym": 110, "cc_export_c_type": 100,
    "cc_flat_image_reference": 100, "check_add_root": 100, "validation_contains_binding": 100,
    "cg_region_value": 90, "lin_clear_empties": 90, "lin_release_scope_claims": 90, "cg_mark_regions": 80,
    "check_in_defer_body": 80, "life_effect_recursive": 80, "opt_has_len_min_raw": 80,
    "validation_fresh_local": 80, "cc_relative_fields": 70, "cg_set_array_anchor": 70,
    "format_token_location": 70, "life_holds": 70, "source_embed_literal": 70, "type_index_sync": 70,
    "cc_bounded_relative_image": 60, "cc_compiler_parallel_used": 60, "cg_result_types": 60,
    "check_copy_roots": 60, "check_float_literal_tree": 60, "check_flow_set_full": 60,
    "check_logical_apply": 60, "check_root_head": 60, "check_valueless_tail": 60,
    "life_cycle_destination": 60, "life_find": 60, "life_isl_can_decode_set": 60, "opt_length_le": 60,
    "validation_c_nested_ref": 60, "cc_fixed": 50, "cc_frame_size": 50, "cc_relative_tail_struct": 50,
    "cc_root_component_size": 50, "cc_tuple_channels": 50, "cc_variable_prefix_frame": 50,
    "cg_region_cursor_slot": 50, "cg_region_publish_at": 50, "cg_sp_call_fix": 50, "cg_sp_call_newnode": 50,
    "check_resolve_component": 50, "life_list_rehash": 50, "life_watch_can_decode_lsyms": 50,
    "model_zero_is_value": 50, "cc_channel_target": 40, "cc_has_yield": 40, "cg_field_defaults": 40,
    "cg_frame_tail_destination": 40, "cg_from_bytes_needs_check": 40, "cg_heap_type_can_grow": 40,
    "cg_owner_read_capacity": 40, "cg_replayable": 40, "cg_snapshot_field": 40, "cg_sp_call_delete": 40,
    "cg_sp_load64": 40, "check_nonnegative_set": 40, "check_obvious_void_body": 40, "check_tail_contains": 40,
    "expansion_query": 40, "life_fpw_field_ord": 40, "life_has_generics": 40, "life_isl_cmp_fn": 40,
    "life_reads_rehash": 40, "life_set_contents": 40, "model_top_const_eq": 40, "opt_add_len_eq_raw": 40,
    "opt_diverges": 40, "type_find": 40, "cache_sp_bytes": 30, "cc_array_value_ref": 30,
    "cc_emit_local_field_store": 30, "cc_emit_simple_while_leaf": 30, "cc_needs_clone": 30,
    "cc_region_width": 30, "cc_self_relative_image": 30, "cc_stage_kind": 30, "cc_stage_leave": 30,
    "cg_byte_record_bound": 30, "cg_capture_pair_slot": 30, "cg_frame_owner": 30,
    "cg_hoist_array_types_disjoint": 30, "cg_hoist_find": 30, "cg_image_owner": 30,
    "cg_index_simple_local": 30, "cg_message_bytes": 30, "cg_normalize": 30, "cg_record_prefix": 30,
    "cg_sp_call_2": 30, "cg_sp_resolve_params": 30, "cg_sp_slot_addr": 30, "cg_temporary": 30,
    "check_bottom": 30, "check_float_constant_tree": 30, "check_flow_set": 30, "check_has_format_hooks": 30,
    "check_literal_scalar": 30, "check_literal_tree": 30, "check_names_storage": 30,
    "check_pattern_literal": 30, "check_push_function": 30, "life_class_frame": 30, "life_isl_enc_root": 30,
    "life_par_vis_mark": 30, "life_same_path": 30, "life_span_rehash": 30, "life_typed_rehash": 30,
    "location_token": 30, "operation_reject_if": 30, "operation_unsigned_leaf": 30,
    "operation_variant_arm": 30, "opt_collect_dep_val": 30, "opt_collect_fact": 30, "opt_collect_name": 30,
    "opt_collect_name_owner": 30, "opt_len_target_into": 30, "parse_accept": 30, "parse_rewind": 30,
    "push_instantiation": 30, "token_column": 30, "type_has_field_defaults": 30, "watch_chk_end_build": 30,
    "watch_chk_save_replay_marks": 30, "wchk_note_op_fn": 30, "ws_fn_is_eligible": 30, "ws_life_clear": 30,
    "ws_pack": 30, "cache_parse_uint": 20, "cc_alias_symbol": 20, "cc_const_scalar_elem": 20,
    "cc_field_index": 20, "cc_fixed_storage": 20, "cc_has_capture": 20, "cc_helper_indirect": 20,
    "cc_image_padding": 20, "cc_indirect": 20, "cc_is_packed": 20, "cc_map_value": 20, "cc_match_bytes": 20,
    "cc_number": 20, "cc_param": 20, "cc_parse_helper_id": 20, "cc_region_call": 20, "cc_region_slot": 20,
    "cc_relative_origin": 20, "cc_run_reference": 20, "cc_run_skip": 20, "cc_split_intern_local": 20,
    "cc_transfer_width": 20, "cg_abort_helper": 20, "cg_allocator_body": 20, "cg_callback_expression": 20,
    "cg_canonical_address": 20, "cg_close_constructor": 20, "cg_const_divisor": 20, "cg_decl_diverges": 20,
    "cg_emit_in_span": 20, "cg_forward_span": 20, "cg_heap_expr_has_call_or_mut": 20,
    "cg_heap_expr_mentions_global": 20, "cg_heap_type_has_ref_or_slice": 20, "cg_index_add_scaled": 20,
    "cg_length_load": 20, "cg_mark_publications": 20, "cg_named_result": 20, "cg_prefix_mapping_body": 20,
    "cg_publish_header": 20, "cg_push_parameter_use": 20, "cg_region_call": 20, "cg_resolve_location": 20,
    "cg_resolve_pointer": 20, "cg_resolver_body": 20, "cg_sp_node_ptr": 20, "cg_sroa_has_padding": 20,
    "cg_vector_memory": 20, "cg_watch_wasm_clear": 20, "cg_wire_advance": 20, "cg_ws_clear_pending": 20,
    "cg_ws_push_ext_line": 20, "check_defer_pointee": 20, "check_effect_remove": 20,
    "check_mark_literal_binding": 20, "check_name_literal": 20, "check_root_index": 20,
    "check_set_assigned": 20, "check_set_narrowed": 20, "check_storage_type": 20, "coro_path_pop": 20,
    "driver_size": 20, "gp_grow_cg_scan_results": 20, "lex_float_integer": 20, "life_assume_link_nc": 20,
    "life_atom_hash": 20, "life_body_or_globals": 20, "life_bump_gval_cell": 20, "life_defer_target_mark": 20,
    "life_depth_note": 20, "life_fpw_hash_type": 20, "life_isl_can_decode_root": 20,
    "life_isl_enc_cls_ord": 20, "life_isl_watch_clear": 20, "life_mark_cell_read": 20,
    "life_mark_root_read": 20, "life_nearest_recursive_slow": 20, "life_paged_set": 20,
    "life_par_enc_root": 20, "life_par_sr_set": 20, "life_par_ss_set": 20, "life_push_future": 20,
    "life_root_relation": 20, "life_set_refs": 20, "life_summary_base_hash": 20, "life_summary_insert": 20,
    "life_summary_seen": 20, "life_target_activation": 20, "life_tf_holds": 20, "lin_set": 20,
    "model_may_same_type": 20, "operation_return": 20, "opt_add_guard_raw": 20, "opt_array_path_into": 20,
    "opt_index_key_into": 20, "opt_kill_field_only": 20, "opt_kill_mutable_arrays": 20,
    "opt_kill_mutable_arrays_only": 20, "opt_kill_ref_indices": 20, "opt_mark_guard_pos": 20,
    "opt_push_map": 20, "opt_push_node_map": 20, "opt_sym_const_ub": 20, "parse_find_ns_alias": 20,
    "parse_next": 20, "parse_refresh": 20, "source_spmd_find_file": 20, "token_ident_key": 20,
    "type_link": 20, "validation_checkfree": 20, "validation_zero_layout": 20, "wB_slice_repoint": 20,
    "warn": 20, "watch_chk_clear_syn_cache": 20, "watch_chk_note_call": 20, "wchk_commit_guses": 20,
    "wchk_set_fn_syms": 20, "wchk_set_replay_key": 20, "ws_apply_post_cg_flags": 20,
    "ws_restore_pre_cg_flags": 20,
}


def cost(name):
    if name in VERY_SLOW:
        return 15
    return 6 if name in SLOW else 3 if name in MEDIUM else 1


def spread(names, costs, count):
    """Divide names into groups with about the same sum of each of their costs."""
    share = {name: costs(name) for name in names}
    loads = [(0, 0)] * count
    owner = {}
    for name in sorted(names, key=lambda name: max(share[name]), reverse=True):
        after = [[load + part for load, part in zip(row, share[name])] for row in loads]
        i = min(range(count), key=lambda i: (max(after[i]), sum(after[i])))
        loads[i] = after[i]
        owner[name] = i
    return owner


def partition(names):
    """Give each function one shard. CI uses the same shards for the runtime checks.

    They follow the proofs and look up their verdicts, so balance both costs.
    """
    # The plan has about 7 runtime seconds per proof cost unit. Scaling
    # by the totals of each new plan moved hundreds of unchanged members
    # between shards when just one ordinary function was appended.
    return spread(names, lambda name: (7 * cost(name), runtime(name)), SHARDS)


def runtime(name):
    return RUNTIME_SECONDS.get(name, 4)


def examples(names):
    """Divide the runtime checks. Each part has functions of one part of the proofs."""
    owner = partition(names)
    parts = []
    for i in range(SHARDS):
        group = [name for name in names if owner[name] == i]
        half = spread(group, lambda name: (runtime(name), 1), EXAMPLES)
        parts.extend([name for name in group if half[name] == j] for j in range(EXAMPLES))
    return parts


def few(names):
    """Divide the runtime checks of a small change, about ten minutes for each job."""
    count = min(-(-sum(map(runtime, names)) // 2000), SHARDS * EXAMPLES)
    owner = spread(names, lambda name: (runtime(name), 1), count)
    return [[name for name in names if owner[name] == i] for i in range(count)]


def plan():
    requests = cli.read_plan(ROOT / "examples/compiler.json", GOOSE / "selfhost/main.goose")
    names = [r.function for r in requests]
    if len(set(names)) != len(names) or len(names) < SHARDS:
        raise ValueError("expected a nonempty partition of unique compiler names")
    # Materialize in original proof-plan order.
    owner = partition(names)
    return {f"compiler-{i + 1}": [n for n in names if owner[n] == i] for i in range(SHARDS)}


def generation(source, requests, tree, folder):
    return cli.extract_many(source, requests, 2, folder, tree, False, hosted_pages=modulecheck.SELFHOST_PAGES)


def identity(index):
    # Stats includes wall times. Each inventory checks its own stats and bindings.
    return {key: index[key] for key in IDENTITY}


def validate(names, result):
    entries = result["entries"]
    if (Counter(item["function"] for item in entries) != Counter(names)
            or len({item["root"] for item in entries}) != len(names)):
        raise ValueError("wrong compiler shard membership")
    expected = {item["function"]: ci_members._sha(item["receipt_sha256"]) for item in entries}
    if result["reproduced"] != expected:
        raise ValueError("missing or mismatched full compiler replay")
    flags = ["--library", "-O2", *modulecheck.hosted_flags(modulecheck.SELFHOST_PAGES), "--check", "--dump-ir"]
    if result["identity"]["flags"] != flags:
        raise ValueError("unexpected hosted profile")


def prove(names, output):
    _, _, _, tree, source, requests = cli.compiler_inputs(GOOSE, 2, True)
    selected = [r for r in requests if r.function in names]
    cli.compare(names, [r.function for r in selected], "compiler shard")
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        folder = Path(tmp)
        with ci_timing.phase("generation"):
            extracted = generation(source, selected, tree, folder)
            path, index = cli.verify_batch(selected, extracted, folder, None, True, tree, False, False)
            del extracted
        archive = json.loads(path.read_bytes(), object_pairs_hook=unique_keys)
        cli.compare(index, archive, "saved shard")
        if os.environ.get("CI_FAST"):
            # Each proof was audited and checked once just now. Only the nightly
            # run does all of it again, to see that a replay gives the same.
            reproduced = {item["function"]: item["receipt_sha256"] for item in index["functions"]}
        else:
            # Full replay audits the archive, re-extracts, re-elaborates and runs
            # BendTT again. Hash the *fresh* receipts in the same encoding as verify.
            fresh = cli.replay_module(path, archive, False, True, False, selected)
            reproduced = {receipt["function"]: digest((json.dumps(receipt, indent=2, ensure_ascii=False) + "\n").encode())
                          for _, _, _, receipt in fresh}
        result = dict(identity=identity(index), entries=index["functions"], reproduced=reproduced)
        validate(names, result)
        ci_members.pack(folder, index, output)
        return result


def rehash(folder, receipt):
    actual = cli.hashes(folder, receipt["wasm"], receipt["format"], "contracts" in receipt)
    cli.compare(receipt["artifacts_sha256"], actual, "assembled artifacts")


def each(check, items):
    """Share independent checks among the cores."""
    return workers.ordered(check, items, min(os.cpu_count(), 4))


def match_replay(folder, entries, requests, extracted):
    """Bind the distributed full replay to this fresh, whole-module extraction."""
    by_name = {item["function"]: item for item in entries}
    if len(by_name) != len(requests) or len(entries) != len(requests):
        raise ValueError("duplicate or missing compiler replay")

    def match(pair):
        request, (model, captured, target, fields) = pair
        item = by_name[request.function]
        root = captured.evidence["root"]
        cli.compare(root, item["root"], "compiler root")
        path = modulecheck.member(folder, root)
        raw = path.read_bytes()
        cli.compare(item["receipt_sha256"], digest(raw), "replayed receipt")
        receipt = json.loads(raw, object_pairs_hook=unique_keys)
        cli.compare(fields, {key: receipt[key] for key in fields}, "replayed inputs")
        cli.compare(str(request.proofs.resolve()) if request.proofs else None, receipt["proofs"], "proof path")
        cli.compare(str(request.contracts.resolve()) if request.contracts else None,
                    receipt.get("contracts", {}).get("path"), "contract path")
        cli.compare(request, cli.original_request(receipt), "replayed proof plan")
        rehash(path.parent, receipt)
        cli.compare(receipt["artifacts_sha256"]["Model.bend"], digest(model), "replayed model")
        cli.compare(receipt["wasm"], target[0].metadata, "replayed target")

    for _ in each(match, zip(requests, extracted, strict=True)):
        pass


def restore(parts, folder):
    expected = plan()
    if parts.keys() != expected.keys():
        raise ValueError("wrong compiler shard set")
    entries = []
    for name, (result, source) in parts.items():
        validate(expected[name], result)
        ci_members.restore(source / "members", folder, result["entries"])
        entries.extend(result["entries"])
    return entries


# Use a module-level worker with paths and data only. No live proof objects
# or compiled code are exchanged between processes.
def recheck_inventory(path, index):
    with ci_timing.phase("replay-inventory"):
        cli.rebuild_inventory(path, index)


def join(parts, folder, tree, requests, extracted):
    # Runtime probes read the new compiler. Restore writes only private
    # member directories. Inventory and receipt checks then read the same
    # complete immutable member set and must agree before any use. Both fork
    # their workers, so no other thread may run then.
    with ThreadPoolExecutor(max_workers=1) as pool:
        samples = pool.submit(cli.compiler_samples, folder, extracted, 2)
        entries = restore(parts, folder)
        cases = samples.result()
    with ci_timing.phase("assembly-receipts"):
        match_replay(folder, entries, requests, extracted)
    with ci_timing.phase("assembly-inventory"):
        path, index = cli.index_batch(folder, True, tree, False, False, False, each=each)
    cli.compare(cli.identify("bend", "version", "bend 2.0.41")[1], index["bend"], "Bend")
    cli.compare({"sha256": digest(cli.kernel_path().read_bytes())}, index["bendtt"], "BendTT")
    for result, _ in parts.values():
        cli.compare(identity(index), result["identity"], "full compiler inputs")
    order = lambda entry: entry["root"]
    cli.compare(sorted(entries, key=order), sorted(index["functions"], key=order), "combined inventory")
    return path, index, cases


def check(parts):
    goosew, _, runner, tree, source, requests = cli.compiler_inputs(GOOSE, 2, True)
    subprocess.run(["bash", "tools/ci_serial.sh", "stdlib"], check=True)
    libraries = cli.compiler_libraries([
        (Path("examples/gate/gate.goose"), Path("examples/gate/plan.json")),
        (Path("examples/linked/lookup.goose"), Path("examples/linked/plan.json")),
        (BUILD / "ci/stdlib.goose", Path("examples/gate/plan.json")),
        (Path("examples/links/list.goose"), Path("examples/links/plan.json"))])
    started = [start_checks("source", source)]
    try:
        return assemble(parts, goosew, runner, tree, source, requests, libraries, started)
    finally:
        for process in started:
            process.kill()
            process.wait()


def start_checks(group, path):
    """Start the checks with changed inputs. They only read `path` and what belongs to it."""
    return subprocess.Popen(["python3", "tools/ci_timing.py", f"compiler-negatives-{group}",
                             "python3", "tests/compiler.py", group, path])


def refuse_failed(started):
    """Stop early if one of these processes has failed."""
    for process in started:
        if process.poll():
            raise ValueError(f"exit code {process.returncode} of {' '.join(map(str, process.args))}")


def assemble(parts, goosew, runner, tree, source, requests, libraries, started):
    folder = Path(tempfile.mkdtemp(prefix="compiler-", dir=BUILD))
    with ci_timing.phase("assemble"):
        extracted = generation(source, requests, tree, folder)
        path, index, samples = join(parts, folder, tree, requests, extracted)
        del extracted
    refuse_failed(started)
    started.append(start_checks("module", path))
    with ci_timing.phase("compiler-self-build-programs"):
        report = cli.finish_compiler(goosew, runner, tree, requests, 2, path, index, samples,
                                     libraries, None, True, parallel=True)

    # Snapshot the outer report and linked module just as manifest.load_archive does.
    # All local CLI invocations still perform the entire replay on one machine.
    snapshots = {file: file.read_bytes() for file in (report, path)}
    # The checks with changed reports and compilers only read the finished
    # report. They overlap the replay, and all must succeed.
    refuse_failed(started)
    started.append(start_checks("report", report))
    # Only the nightly run also does all of this a second time.
    if not os.environ.get("CI_FAST"):
        replay(report, path, index, requests, snapshots, source, folder)
    for process in started:
        process.wait()
    refuse_failed(started)
    summary = manifest.summarize(folder, index, json.loads(snapshots[report])["calls"], "full",
                                 all_diagnoses(parts, index["ir_sha256"]))
    (BUILD / "ci/manifest.json").write_text(json.dumps(summary, indent=2) + "\n")
    subprocess.run(["bash", "tools/ci_serial.sh", "parallel-coverage", report], check=True)
    if any(file.read_bytes() != data for file, data in snapshots.items()):
        raise ValueError("receipt changed during coverage checks")


def diagnose(shard):
    """Say why functions can't be read, for the coverage report. Each shard reads a part of all functions.

    The milestones want no such reason for a proved function, but the
    inventory reads each of those itself. The list depends only on the
    checked IR, the sources and the program that reads them.
    """
    goosew, _, _, tree, source, _ = cli.compiler_inputs(GOOSE, 2, True)
    raw = cli.checked_ir(goosew, source, 2, True, modulecheck.SELFHOST_PAGES)[2]
    ir = json.loads(raw)
    roots = list(modulecheck.declarations(ir, tree))
    first = int(shard.rpartition("-")[2]) - 1
    files = [*map(Path, ir["sources"]), *sorted((ROOT / "trusted").glob("*.py")), ROOT / "tools/manifest.py"]
    inputs = ["diagnoses", sys.version, digest(raw), [digest(path.read_bytes()) for path in files]]
    found = []
    with ci_timing.phase("diagnoses"):
        # Always twelve parts, so that a PR finds those of the nightly run.
        for i in range(first, 12, SHARDS):
            part = roots[i::12]
            found.extend(remembered([*inputs, part], lambda: list(manifest.diagnose_all(ir, tree, part).items())))
    return dict(ir_sha256=digest(raw), found=found)


def all_diagnoses(parts, ir_sha256):
    found = {}
    for result, _ in parts.values():
        cli.compare(ir_sha256, result["diagnoses"]["ir_sha256"], "diagnosed compiler")
        for root, reason in result["diagnoses"]["found"]:
            if root in found:
                raise ValueError("a function was diagnosed twice")
            found[root] = tuple(reason)
    return found


def remembered(inputs, make):
    """Keep a JSON value beside the verdicts of tools/ci_memo.py, and reuse it where CI reuses those."""
    new, old = os.environ.get("CI_MEMO_NEW"), os.environ.get("CI_MEMO_STORE")
    key = digest(json.dumps(inputs).encode())
    reuse = os.environ.get("CI_MEMO_REUSE") in ("true", "run")
    if found := ci_memo.lookup([store for store in (new, old) if store and reuse], key, ROOT):
        if log := os.environ.get("CI_MEMO_LOG"):
            with open(log, "ab", buffering=0) as stream:
                stream.write(f"{inputs[0]} {key}\n".encode())
        return json.loads(found[1])
    value = make()
    if new:
        ci_memo.record(new, key, ci_memo.pack(key, 0, json.dumps(value).encode(), b"", None, ROOT))
    return value


def replay(report, path, index, requests, snapshots, source, folder):
    with ci_timing.phase("compiler-report-replay"):
        saved = json.loads(snapshots[report], object_pairs_hook=unique_keys)
        cli.compare(modulecheck.COMPILER_REPORT, saved["format"], "compiler report format")
        inputs = cli.compiler_report_inputs(saved, GOOSE)
        cli.compare((path, index, requests), inputs[:3], "linked compiler")
        # Independently reconstruct the saved inventory while building a
        # fresh compiler. Neither result is accepted without the other.
        with ProcessPoolExecutor(max_workers=1, mp_context=multiprocessing.get_context("spawn")) as pool:
            verified = pool.submit(recheck_inventory, path, index)
            fresh = cli.extract_many(source, requests, 2, library=True, hosted_pages=modulecheck.SELFHOST_PAGES)
            match_replay(folder, index["functions"], requests, fresh)
            verified.result()
        cli.finish_compiler_replay(saved, inputs, fresh, parallel=True)
        del fresh
        if any(file.read_bytes() != data for file, data in snapshots.items()):
            raise ValueError("receipt changed during replay")


def inherited(names, previous, destination):
    """Validate the old replay and copy only members still in this shard."""
    source, old_names, result, same = previous
    validate(old_names, result)
    keep = set(names) & same & set(old_names)
    if not keep:
        return None
    entries = [item for item in result["entries"] if item["function"] in keep]
    ci_members.copy_subset(source / "members", destination, entries, result["identity"]["wasm_sha256"])
    return dict(identity=result["identity"], entries=entries,
                reproduced={name: result["reproduced"][name] for name in keep})


def complete(names, output, saved, members):
    """A fresh batch and its full replay contain only the remaining requests."""
    missing = [name for name in names if name not in saved["reproduced"]]
    if missing:
        fresh = prove(missing, output)
        cli.compare(saved["identity"], fresh["identity"], "base and new compiler inputs")
        saved["entries"].extend(fresh["entries"])
        saved["reproduced"].update(fresh["reproduced"])
        # Blobs with the same digest are shared by independent members.
        for blob in members.iterdir():
            if not (output / blob.name).exists():
                blob.rename(output / blob.name)
    else:
        members.rename(output)
    validate(names, saved)
    return saved
