"""Partition only the independent member work of the hosted compiler check."""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import json
import multiprocessing
from pathlib import Path
import runpy
import subprocess
import tempfile
from types import SimpleNamespace

from tools import ci_members, ci_timing, manifest
from trusted import modulecheck
from trusted.contracts import unique_keys
from trusted.kernel import digest


ROOT = Path(__file__).resolve().parents[1]
GOOSE = ROOT.parent / "goose-to-wasm"
BUILD = ROOT / "build"
cli = SimpleNamespace(**runpy.run_path(str(ROOT / "gooxedo")))
SHARDS = 12

# Coarse scheduling hints, never proof inputs. Both hosted runs saw these
# long dispatch-to-receipt intervals. Logging happens in request order, so
# this includes time behind earlier work. Unknown names take the base cost.
SLOW = {
    "cg_scale_index", "cg_const_integer", "wa_const", "wa_add", "wc_load", "wc_store",
    "wb_i32", "wb_i64", "cg_slot_size", "cc_image_type", "cc_variable_enum_image",
    "cc_size_class", "cg_byte_record", "opt_key_unsigned_raw", "cg_borrowed_sequence",
    "parse_find_ns_alias", "life_fpw_hash_type", "cc_fixed_storage", "cc_stage_kind", "cc_relative_fields",
    "cc_relative_tail_struct", "cc_frame_size", "cc_root_component_size",
    "cg_allocator_body", "cg_float_wrap_body", "cg_header_publish_body", "cg_prefix_mapping_body",
    "cg_resolver_body",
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
    "cg_record_image": 480, "check_float_literal_tree": 470, "cg_byte_record": 420,
    "check_float_constant_tree": 380, "cc_number": 260, "wa_const": 260, "check_root_index": 250,
    "cache_sp_bytes": 240, "type_link": 240, "cc_memo_set2": 230, "wb_i32": 220, "check_bottom": 200,
    "cc_array_value_ref": 200, "cc_relative_fields": 190, "check_literal_scalar": 190, "opt_add_guard_raw": 190,
    "cc_emit_local_field_store": 180, "check_literal_tree": 180, "driver_size": 180, "expansion_query": 180,
    "cc_fixed_storage": 170, "check_resolve_component": 170, "cc_needs_clone": 160, "cc_region_width": 160,
    "cc_variable_prefix_frame": 160, "driver_set_target": 160, "cg_wire_advance": 150, "cc_u64": 140,
    "cg_const_integer": 140, "cg_frame_owner": 140, "cg_scan_node_flag": 140, "cc_relative_tail_struct": 180, "cc_frame_size": 420, "cc_root_component_size": 420, "driver_set_color": 140,
    "driver_set_error_format": 140, "cg_scan_capture_edge": 120, "check_align": 120, "check_root_head": 120,
    "life_leaf_offered": 120, "life_par_set_wl_r2s": 120, "life_par_ss_set": 120, "opt_add_nonneg": 120,
    "opt_mul_safe": 120, "validation_fresh_local": 120, "cc_region_call": 110, "cc_self_relative_image": 110,
    "cg_heap_expr_mentions_sym": 110, "cg_memo_write": 110, "cg_scan_region": 110, "check_copy_roots": 110,
    "opt_index_key_into": 110, "wb_i64": 110, "cc_region_argument": 100, "cc_temporary_ref": 100,
    "cg_scale_index": 100, "cg_scan_edge": 100, "check_in_defer_body": 100, "operation_array_operand": 100,
    "set_node_float": 100, "validation_contains_binding": 100, "wb_signed_op": 100, "cc_stage_kind": 90,
    "cc_undef": 90, "check_add_root": 90, "life_next_live": 90, "life_push_future": 90,
    "push_instantiation": 90, "wa_add": 90, "cc_self_run": 80, "cg_result_types": 80,
    "life_effect_recursive": 80, "life_next_holder": 80, "life_next_local_holder": 80, "parse_trusted": 80,
    "token_ident_key": 80, "cg_vector_offset": 70, "driver_number": 70, "life_isl_enc_cls_ord": 70,
    "opt_sym_const_ub": 70, "set_token_float": 70, "wc_store": 70, "cache_get_u32": 60, "cc_restore": 60,
    "cc_type": 60, "cg_replayable": 60, "gp_grow_nodes": 60, "life_paged_get": 60, "life_watch_decode_lsym": 60,
    "lin_is_storage_place": 60, "opt_array_path_into": 60, "wc_load": 60, "cc_cursor_symbol": 50,
    "gp_grow_cc_results": 50, "gp_grow_cg_body_results": 50, "gp_grow_cg_scan_results": 50,
    "gp_grow_cg_symbol_ids": 50, "gp_grow_check_scope_column": 50, "gp_grow_opt_body_results": 50,
    "gp_grow_opt_fact_deltas": 50, "gp_grow_opt_i32": 50, "gp_grow_parse_imports": 50, "gp_grow_u8": 50,
    "life_leaf_offered_in": 50, "opt_len_target_into": 50, "wchk_op_bucket_key": 50, "cache_get_u8": 40,
    "cc_memo_prepare": 40, "cc_ref_start": 40, "cc_ref_temp": 40, "cc_set": 60, "cc_run_reference": 40, "cc_split_match": 40,
    "cc_zero_initializer": 40, "cg_allocator_body": 40, "cg_decl_diverges": 40, "cg_float_wrap_body": 40,
    "cg_header_publish_body": 40, "cg_prefix_mapping_body": 40, "cg_scan_patch": 40, "cg_tee": 40,
    "check_numeric_value_type": 40, "gp_grow_cg_fixups": 40, "gp_grow_opt_proofs": 40,
    "life_kill_matches_root": 40, "parse_at_const_assert": 40, "parse_find_ns_alias": 40, "wb_slice_s": 40,
    "append_child": 30, "cc_match_bytes": 30, "cg_hoist_array_types_disjoint": 30, "cg_record": 30,
    "cg_resolver_body": 30, "cg_save": 30, "cg_set": 30, "check_constant_wrap": 30, "check_list_push": 30,
    "gp_grow_cc_edges": 30, "gp_grow_cg_calls": 30, "gp_grow_cg_reqs": 30, "gp_grow_parse_idents": 30,
    "life_assume_meta": 30, "life_field_killed": 30, "life_has_class_root": 30, "life_isl_can_decode_root": 30,
    "life_root_class": 30, "operation_field_operand": 30, "opt_bound_proven": 30, "opt_has_nonneg": 30,
    "opt_pool_path": 30, "opt_unwrap_wide_cast": 30, "validation_array_type": 30, "validation_zero_layout": 30,
    "wchk_type_is_unlaid": 30, "cache_sip_round": 20, "cache_sp_i64": 20, "cc_memo_set_bool": 20,
    "cc_parallel_range_name": 20, "cg_call_sroa_return": 20, "cg_control": 20, "cg_fresh_aggregate_expr": 20,
    "cg_get": 20, "cg_named_prefix": 20, "cg_record_initializer": 20, "cg_scalar_only_import": 20,
    "cg_temp_node_pins": 20, "check_init_binding": 20, "check_need_active": 20, "check_reference_kind": 20,
    "driver_help": 20, "gp_grow_cc_names": 20, "gp_grow_cg_scan_patches": 20, "gp_grow_opt_u8": 20,
    "gp_grow_tokens": 20, "life_assume_hash": 20, "life_frame_for": 20, "life_has_bytes": 20,
    "life_par_sr_get": 20, "life_par_ss_get": 20, "life_reached": 20, "life_set_has_nonstatic": 20,
    "life_set_kept": 20, "life_slice_slot_params": 20, "life_storage_path": 20, "lin_var_named": 20,
    "opt_array_element": 20, "opt_key_unsigned_raw": 20, "opt_mapped_symbol": 20, "parse_link": 20,
    "source_blessed": 20, "source_shader_stage": 20, "wb_slice_u": 20,
    "cg_ws_push_unique_res": 30, "ws_push_unique_i32": 30, "ws_specs_same_order": 20, "ww": 20,
}


def cost(name):
    return 6 if name in SLOW else 3 if name in MEDIUM else 1


def partition(names):
    """Give each function one shard. CI uses the same shards for the runtime checks.

    They follow the proofs and look up their verdicts, so balance both costs.
    """
    costs = {name: (cost(name), RUNTIME_SECONDS.get(name, 2)) for name in names}
    whole = [sum(column) for column in zip(*costs.values())]
    share = {name: [part / total for part, total in zip(costs[name], whole)] for name in names}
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
        # Full replay audits the archive, re-extracts, re-elaborates and runs
        # BendTT again. Hash the *fresh* receipts in the same encoding as verify.
        archive = json.loads(path.read_bytes(), object_pairs_hook=unique_keys)
        cli.compare(index, archive, "saved shard")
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


def match_replay(folder, entries, requests, extracted):
    """Bind the distributed full replay to this fresh, whole-module extraction."""
    by_name = {item["function"]: item for item in entries}
    if len(by_name) != len(requests) or len(entries) != len(requests):
        raise ValueError("duplicate or missing compiler replay")
    for request, (model, captured, target, fields) in zip(requests, extracted, strict=True):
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


# Use module-level workers with paths and data only. No live proof objects
# or compiled code are exchanged between processes.
def index_module(folder, tree):
    with ci_timing.phase("assembly-inventory"):
        return cli.index_batch(folder, True, tree, False, False, False)


def recheck_inventory(path, index):
    with ci_timing.phase("replay-inventory"):
        cli.rebuild_inventory(path, index)


def join(parts, folder, tree, requests, extracted):
    # Runtime probes read the new compiler. Restore writes only private
    # member directories. Inventory and receipt checks then read the same
    # complete immutable member set and must agree before any use.
    with ThreadPoolExecutor(max_workers=1) as pool:
        samples = pool.submit(cli.compiler_samples, folder, extracted, 2)
        entries = restore(parts, folder)
        cases = samples.result()
    with ProcessPoolExecutor(max_workers=1, mp_context=multiprocessing.get_context("spawn")) as pool:
        rebuilt = pool.submit(index_module, folder, tree)
        match_replay(folder, entries, requests, extracted)
        path, index = rebuilt.result()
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
    folder = Path(tempfile.mkdtemp(prefix="compiler-", dir=BUILD))
    with ci_timing.phase("assemble"):
        extracted = generation(source, requests, tree, folder)
        # The coverage report reads all declarations of the compiler, proved or
        # not. That needs only its checked IR, so it overlaps everything else.
        reader = ProcessPoolExecutor(max_workers=1, mp_context=multiprocessing.get_context("spawn"))
        diagnoses = reader.submit(diagnose, folder / "Checked.json", tree)
        reader.shutdown(wait=False)
        path, index, samples = join(parts, folder, tree, requests, extracted)
        del extracted
    with ci_timing.phase("compiler-self-build-programs"):
        report = cli.finish_compiler(goosew, runner, tree, requests, 2, path, index, samples,
                                     libraries, None, True, parallel=True)

    # Snapshot the outer report and linked module just as manifest.load_archive does.
    # All local CLI invocations still perform the entire replay on one machine.
    snapshots = {file: file.read_bytes() for file in (report, path)}
    # The checks with changed reports and compilers only read the finished
    # report. They overlap the replay, and both must succeed.
    negatives = subprocess.Popen(["python3", "tools/ci_timing.py", "compiler-negatives",
                                  "python3", "tests/compiler.py", report])
    try:
        replay(report, path, index, requests, snapshots, source, folder)
        if negatives.wait():
            raise ValueError("the checks with changed reports failed")
    finally:
        negatives.kill()
        negatives.wait()
    checked, found = diagnoses.result()
    cli.compare(index["ir_sha256"], checked, "diagnosed compiler")
    summary = manifest.summarize(folder, index, json.loads(snapshots[report])["calls"], "full", found)
    (BUILD / "ci/manifest.json").write_text(json.dumps(summary, indent=2) + "\n")
    subprocess.run(["bash", "tools/ci_serial.sh", "parallel-coverage", report], check=True)
    if any(file.read_bytes() != data for file, data in snapshots.items()):
        raise ValueError("receipt changed during coverage checks")


def diagnose(checked, tree):
    """Read every declaration for the coverage report, in a process of its own."""
    raw = checked.read_bytes()
    return digest(raw), manifest.diagnose_all(json.loads(raw), tree)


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
