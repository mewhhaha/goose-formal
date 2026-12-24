"""Run one isolated part of tests/check.py, or print the full regression plan."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import check
from tools import ci_compiler
from trusted.contracts import unique_keys


GROUPS = {
    "regression-core": (check.core_checks, check.final_checks),
    "regression-arithmetic": (check.arithmetic_checks,),
    "regression-library": (check.library_checks, check.wasm_functions),
    "regression-frontend": (check.frontend_suite, check.writer_checks,
                            check.compiler_reads, check.growth, check.interner, check.moved_loads),
    "regression-rows": (check.row_push,),
    "regression-agreed": (check.agreed,),
}
EXAMPLE_SHARDS = 10
# Coarse scheduling hints in worker seconds from one run without verdicts, never proof
# inputs. A missing or outdated name only affects balance.
PROOF_SECONDS = 12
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
FLAGS = ["--library", "-O2", "--check", "--dump-ir"]
INPUTS = ("flags", "ir_sha256", "sources_sha256", "extractor_sha256", "goosew", "bend", "bendtt")


def plan():
    """Describe all work without configuring tools or executing any checks."""
    serial = (*check.STANDARD_CHECKS, *check.SELFHOST_CHECKS, check.final_checks)
    if Counter(fn for group in GROUPS.values() for fn in group) != Counter(serial):
        raise ValueError("regression groups do not match the serial suite")
    result = {key: {"work": [fn.__name__ for fn in group], "roots": []}
              for key, group in GROUPS.items()}

    requests = json.loads(check.COMPILER_PLAN.read_bytes(), object_pairs_hook=unique_keys)
    names = [r["function"] for r in requests]
    if (any(not isinstance(name, str) or not name.strip() for name in names)
            or len(set(names)) != len(names) or any("params" in r for r in requests)):
        raise ValueError("compiler examples require unique function names without overload selectors")
    if any(name not in names for name, *_ in check.COMPILER_CASES):
        raise ValueError("missing compiler example required by a regression check")
    # Allocate expensive examples first. Keep the original plan order in a shard.
    cost = lambda name: PROOF_SECONDS * ci_compiler.cost(name) + RUNTIME_SECONDS.get(name, 1)
    owner = ci_compiler.balance(names, EXAMPLE_SHARDS, cost)
    for i in range(EXAMPLE_SHARDS):
        roots = [name for name in names if owner[name] == i]
        work = [f"compiler_runtime:{name}" for name in roots]
        work.extend(f"{case.__name__}:{name}" for name, case, *_ in check.COMPILER_CASES if name in roots)
        result[f"regression-examples-{i + 1}"] = {"work": work, "roots": roots}

    ids = [item for shard in result.values() for item in shard["work"]]
    roots = [name for shard in result.values() for name in shard["roots"]]
    if Counter(roots) != Counter(names):
        raise ValueError("incomplete compiler example partition")
    if len(set(ids)) != len(ids) or any(not shard["work"] for shard in result.values()):
        raise ValueError("duplicate work or empty regression shard")
    return result


def check_identity(value):
    if (not isinstance(value, dict) or set(value) != {*INPUTS, "wasm_sha256"}
            or value["flags"] != FLAGS or not isinstance(value["sources_sha256"], dict)
            or not value["sources_sha256"]):
        raise ValueError("invalid compiler example profile")
    hashes = [value["ir_sha256"], value["wasm_sha256"], value["extractor_sha256"],
              *value["sources_sha256"].values()]
    for name in ("goosew", "bend", "bendtt"):
        tool = value[name]
        fields = {"sha256"} if name == "bendtt" else {"sha256", "version"}
        if (not isinstance(tool, dict) or set(tool) != fields
                or ("version" in fields and (not isinstance(tool["version"], str) or not tool["version"]))):
            raise ValueError(f"invalid tool identity for {name}")
        hashes.append(tool["sha256"])
    if any(not isinstance(sha, str) or not re.fullmatch("[0-9a-f]{64}", sha) for sha in hashes):
        raise ValueError("invalid compiler example digest")


def identity(folders):
    """The aggregator also compares these inputs across all compiler example jobs."""
    common = None
    for name, folder in folders.items():
        receipt = json.loads((folder / "receipt.json").read_bytes(), object_pairs_hook=unique_keys)
        current = {key: receipt[key] for key in INPUTS}
        current["wasm_sha256"] = receipt["artifacts_sha256"]["Module.wasm"]
        if receipt["function"] != name:
            raise ValueError("unexpected compiler example")
        if common is not None and current != common:
            raise ValueError("compiler examples do not share the same compilation inputs")
        common = current
    check_identity(common)
    return common


def validate(results):
    """Check exact per-job evidence and one common compilation across the entire plan."""
    pending = plan()
    common = None
    for result in results:
        expected = pending.pop(result["shard"], None)
        if expected is None:
            raise ValueError("duplicate or unknown regression shard")
        fields = {"shard", "work", "roots"}
        if expected["roots"]:
            fields.add("identity")
            current = result.get("identity")
            check_identity(current)
            if common is not None and current != common:
                raise ValueError("compiler example shards disagree on compilation inputs")
            common = current
        if set(result) != fields or any(result[key] != expected[key] for key in expected):
            raise ValueError("unexpected regression work or roots")
    if pending:
        raise ValueError(f"missing regression shards: {sorted(pending)}")
    return common


def run(shard):
    if not __debug__:
        raise RuntimeError("regression checks require Python assertions")
    original = check.COMPILER_PLAN.read_bytes()
    expected = plan()[shard]
    check.configure(os.environ["GOOSEW"], os.environ["SELFHOST"])
    if not (check.SELFHOST / "main.goose").is_file():
        raise ValueError("missing selfhost checkout")
    result = {"shard": shard, "work": [], "roots": []}
    with tempfile.TemporaryDirectory(prefix=f"{shard}-") as directory:
        work = Path(directory)
        if shard in GROUPS:
            for fn in GROUPS[shard]:
                fn(work)
                result["work"].append(fn.__name__)
        else:
            folders, done = check.compiler_examples(work, expected["roots"])
            result.update(work=done, roots=list(folders), identity=identity(folders))
    if original != check.COMPILER_PLAN.read_bytes() or any(result[key] != expected[key] for key in expected):
        raise ValueError("regression work did not match the original plan")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shard", nargs="?", choices=plan())
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.shard is None and args.output is None:
        print(json.dumps(plan()))
    elif args.shard is None or args.output is None:
        parser.error("provide both SHARD and --output to execute a regression shard")
    else:
        result = run(args.shard)
        with args.output.open("x") as stream:
            json.dump(result, stream)


if __name__ == "__main__":
    main()
