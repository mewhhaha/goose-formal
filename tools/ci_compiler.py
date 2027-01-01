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
SHARDS = 12

# Coarse scheduling hints, never proof inputs. For longer jobs use the
# per-function Bend timings, independent of receipt order. Most very
# slow proofs take at least five minutes. Two new writers also keep the
# kernel busy on multi-megabyte scripts. Unknown names take the base cost.
VERY_SLOW = {
    "lin_clear_empties", "lin_release_scope_claims", "check_logical_apply",
    "cc_array_value_ref", "cc_frame_size", "cc_relative_tail_struct", "cc_root_component_size",
    "ci_emit_type_decls", "cg_resolver_body", "cg_sp_dropnode", "life_holds_walk", "life_set_live", "node_extra_index",
    "validation_c_nested_ref",
    "cg_mark_regions", "cg_sp_load64", "check_effect_remove", "life_mod_map_get", "life_walk_set_has",
    "lex_float_integer", "token_column", "cc_export_c_type", "cc_param",
    "source_spmd_find_file",
    "life_class_slot", "life_summary_reserve", "life_target_activation",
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
# Seconds of a runtime check whose changed bodies need new verdicts.
RUNTIME_SECONDS = {
    "ci_emit_type_decls": 240,
    "life_summary_reserve": 420, "life_span_rehash": 420, "life_typed_rehash": 420,
    "cg_record_image": 620, "cg_byte_record": 330, "cc_frame_size": 250, "cg_heap_expr_mentions_sym": 210,
    "lin_clear_empties": 210, "lin_release_scope_claims": 210, "check_logical_apply": 210,
    "check_storage_type": 200, "check_push_function": 190, "opt_len_target_into": 190,
    "check_name_literal": 190, "cc_emit_simple_while_leaf": 180,
    "check_float_constant_tree": 180,
    "check_float_literal_tree": 180, "check_resolve_component": 180, "cc_relative_tail_struct": 170,
    "validation_c_nested_ref": 150,
    "lex_float_integer": 180, "token_column": 180, "cc_export_c_type": 620, "cc_param": 220,
    "source_spmd_find_file": 150,
    "life_class_slot": 120,
    "life_target_activation": 150,
    "driver_daemon_sock": 90,
    "life_prep_ev": 90,
    "life_mod_map_get": 150,
    "cg_normalize": 170, "cache_sp_bytes": 160, "cc_stage_kind": 160, "check_bottom": 160,
    "life_fpw_field_ord": 160, "cg_hoist_array_types_disjoint": 150, "cc_relative_fields": 140,
    "check_nonnegative_set": 140,
    "opt_array_path_into": 140, "cc_variable_prefix_frame": 130, "cg_frame_owner": 130, "expansion_query": 130,
    "cc_root_component_size": 120, "check_copy_roots": 120, "check_in_defer_body": 120,
    "life_effect_recursive": 120, "node_extra_index": 120, "token_ident_key": 120, "cc_array_value_ref": 110,
    "cg_wire_advance": 110, "check_literal_scalar": 110, "check_literal_tree": 110, "check_root_head": 110,
    "format_token_location": 110, "life_isl_enc_cls_ord": 110, "opt_index_key_into": 110,
    "validation_contains_binding": 110, "cg_result_types": 100, "cg_save": 100, "cg_set": 100, "life_find": 100,
    "coro_path_pop": 90,
    "cc_emit_local_field_store": 90, "cc_fixed": 90, "check_add_root": 90, "opt_collect_fact": 90,
    "opt_add_bits": 90, "opt_mul_bits": 90, "opt_has_len_min_raw": 90, "parse_find_ns_alias": 90, "wchk_add_mdep": 90,
    "cache_sip_round": 80, "cache_sp_i64": 80,
    "cc_channels_address": 80, "cc_fixed_storage": 80, "cc_region_width": 80, "cc_split_match": 80,
    "cg_decl_diverges": 80, "cg_tee": 80, "check_numeric_value_type": 80, "check_tail_contains": 80,
    "life_assume_meta": 80, "life_isl_can_decode_root": 80, "model_top_const_eq": 80,
    "opt_unwrap_wide_cast": 80, "validation_fresh_local": 80, "ws_specs_same_order": 80, "cc_cursor_symbol": 70,
    "cc_match_bytes": 70, "cc_run_reference": 70, "cc_temporary_ref": 70, "cg_get": 70, "cg_replayable": 70,
    "cg_snapshot_field": 70, "check_proven_nonnull": 70, "life_defer_target_mark": 70, "life_frame_for": 70,
    "life_reached": 70, "model_may_same_type": 70, "opt_diverges": 70, "opt_has_nonneg": 70,
    "opt_sym_const_ub": 70, "type_link": 70, "validation_array_type": 70, "validation_zero_layout": 70,
    "wc_load": 70, "wc_store": 70, "cache_expect": 60, "cg_heap_type_has_ref_or_slice": 60,
    "cg_may_contain_owner": 60, "cg_scalar_only_import": 60, "cg_sp_node_ptr": 60, "check_empty_tree": 60,
    "check_need_active": 60, "check_obvious_void_body": 60, "check_place_root": 60, "check_valueless_tail": 60,
    "driver_size": 60, "life_kill_matches_root": 60, "life_next_live": 60, "life_next_local_holder": 60,
    "life_root_class": 60, "life_slice_slot_params": 60, "opt_add_len_eq_raw": 60, "opt_length_le": 60,
    "type_index_sync": 60, "append_child": 50, "cache_get_u8": 50, "cache_parse_uint": 50, "cc_id": 50,
    "cc_memo_set_bool": 50, "cc_needs_clone": 50, "cc_undef": 50, "cg_borrowed_sequence": 50,
    "cg_call_sroa_return": 50, "cg_field_defaults": 50, "cg_heap_expr_has_call_or_mut": 50,
    "cg_sp_call_newnode": 50, "cg_terminal": 50, "check_namespace_in": 50, "check_pattern_literal": 50,
    "check_reference_kind": 50, "driver_link_flags": 50, "gp_grow_nodes": 50, "life_defer_target_hold_mark": 50,
    "life_field_killed": 50, "life_fpw_hash_type": 50, "life_root_is_slot_container": 50,
    "life_value_roots": 50, "lin_is_storage_place": 50, "lin_var_named": 50, "operation_array_operand": 50,
    "operation_unsigned_leaf": 50, "opt_add_guard_raw": 50, "opt_add_nonneg": 50, "type_find": 50,
    "type_has_field_defaults": 50, "wchk_op_bucket_key": 50, "ws_count": 50, "cc_alias_symbol": 40,
    "cc_has_yield": 40, "cc_region_call": 40, "cc_self_relative_image": 40, "cc_type": 40, "cg_begin": 40,
    "cg_control": 40, "cg_end": 40, "cg_frame_address": 40, "cg_fresh_aggregate_expr": 40,
    "cg_heap_expr_mentions_global": 40, "cg_private_place": 40, "cg_record": 40, "cg_record_initializer": 40,
    "cg_temp_node_pins": 40, "check_branch_array_literal": 40, "check_constant_wrap": 40,
    "check_function_cutoff": 40, "check_init_binding": 40, "driver_opt_flag": 40, "gp_grow_cg_body_results": 40,
    "gp_grow_cg_calls": 40, "gp_grow_cg_fixups": 40, "gp_grow_cg_scan_results": 40,
    "gp_grow_opt_body_results": 40, "gp_grow_opt_fact_deltas": 40, "gp_grow_opt_i32": 40, "life_for_path": 40,
    "life_has_bytes": 40, "life_next_holder": 40, "life_par_sr_set": 40, "life_par_ss_set": 40,
    "life_set_has_nonstatic": 40, "life_storage_path": 40, "operation_field_operand": 40,
    "opt_bound_proven": 40, "push_instantiation": 40, "ws_len": 40, "cc_const_scalar_elem": 30,
    "cc_emit_indirect_wrap": 30, "cc_loop_path": 30, "cc_memo_prepare": 30, "cc_number": 30, "cc_ref_start": 30,
    "cc_ref_temp": 30, "cc_region_argument": 30, "cc_relative_origin": 30, "cc_restore": 30, "cc_self_run": 30,
    "cc_set": 30, "cc_u64": 30, "cc_zero_initializer": 30, "cg_index_effects": 30, "cg_mark_publications": 30,
    "cg_memo_set": 30, "cg_memo_write": 30, "cg_named_prefix": 30, "cg_record_has_self": 30,
    "cg_scan_patch": 30, "cg_sp_dropnode": 30, "check_list_push": 30, "driver_help": 30, "driver_number": 30,
    "driver_set_color": 30, "driver_set_error_format": 30, "expansion_hide": 30, "gp_grow_cc_edges": 30,
    "gp_grow_cc_names": 30, "gp_grow_cc_results": 30, "gp_grow_cg_reqs": 30, "gp_grow_cg_scan_patches": 30,
    "gp_grow_cg_symbol_ids": 30, "gp_grow_check_scope_column": 30, "gp_grow_opt_u8": 30,
    "gp_grow_parse_idents": 30, "gp_grow_parse_imports": 30, "gp_grow_tokens": 30, "gp_grow_u8": 30,
    "life_alt_same": 30, "life_has_class_root": 30, "life_leaf_offered_in": 30, "life_par_sr_get": 30,
    "life_push_future": 30, "life_set_kept": 30, "opt_has_defer": 30, "opt_key_unsigned_raw": 30,
    "opt_mapped_symbol": 30, "opt_pool_path": 30, "parse_link": 30, "wa_add": 30, "ww": 30, "cache_get_u32": 20,
    "cache_sp_u8": 20, "cc_function_result": 20, "cc_memo_set2": 20, "cg_close_constructor": 20,
    "cg_const_divisor": 20, "cg_const_integer": 20, "cg_receiving": 20, "cg_restore_publications": 20,
    "cg_scale_index": 20, "cg_scan_capture_edge": 20, "cg_scan_edge": 20, "cg_scan_node_flag": 20,
    "cg_scan_print_root": 20, "cg_scan_region": 20, "cg_scan_symbol_flag": 20, "cg_vector_offset": 20,
    "cg_ws_pack_hflags": 20, "cg_ws_push_unique_res": 20, "check_align": 20, "check_defer_pointee": 20,
    "check_root_index": 20, "diag_append_did_you_mean": 20, "driver_error": 20, "driver_set_runner": 20,
    "driver_set_target": 20, "float_bits": 20, "gp_barrier": 20, "gp_editor_tool": 20, "gp_grow_opt_proofs": 20,
    "guide_usage": 20, "life_assume_hash": 20, "life_leaf_offered": 20, "life_named_result_push": 20,
    "life_paged_get": 20, "life_par_set_wl_r2s": 20, "life_par_ss_get": 20, "opt_float_value": 20,
    "opt_mul_safe": 20, "opt_sym_has_guard": 20, "set_node_float": 20, "set_token_float": 20,
    "type_holds_linear": 20, "wa_const": 20, "wa_op": 20, "watch_chk_clear_syn_cache": 20,
    "watch_chk_note_call": 20, "wb_f32": 20, "wb_f64": 20, "wb_i32": 20, "wb_i64": 20, "wb_signed_op": 20,
    "wb_slice_s": 20, "wb_slice_u": 20, "ws_push_unique_i32": 20,
}


def cost(name):
    if name in VERY_SLOW:
        return 15
    return 6 if name in SLOW else 3 if name in MEDIUM else 1


def partition(names):
    """Give each function one shard. CI uses the same shards for the runtime checks.

    They follow the proofs and look up their verdicts, so balance both costs.
    """
    # The plan has about 20 runtime seconds per proof cost unit. Scaling
    # by the totals of each new plan moved hundreds of unchanged members
    # between shards when just one ordinary function was appended.
    share = {name: (20 * cost(name), RUNTIME_SECONDS.get(name, 2)) for name in names}
    loads = [[0, 0] for _ in range(SHARDS)]
    owner = {}
    for name in sorted(names, key=lambda name: max(share[name]), reverse=True):
        after = [[load + part for load, part in zip(row, share[name])] for row in loads]
        i = min(range(SHARDS), key=lambda i: (max(after[i]), sum(after[i])))
        loads[i] = after[i]
        owner[name] = i
    return owner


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
    part = list(modulecheck.declarations(ir, tree))[int(shard.rpartition("-")[2]) - 1::SHARDS]
    files = [*map(Path, ir["sources"]), *sorted((ROOT / "trusted").glob("*.py")), ROOT / "tools/manifest.py"]
    inputs = ["diagnoses", sys.version, digest(raw), [digest(path.read_bytes()) for path in files], part]
    with ci_timing.phase("diagnoses"):
        found = remembered(inputs, lambda: list(manifest.diagnose_all(ir, tree, part).items()))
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
