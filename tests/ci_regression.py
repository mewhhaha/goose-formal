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
    "regression-library": (check.library_checks,),
    "regression-frontend": (check.frontend_suite, check.writer_checks,
                            check.compiler_reads, check.growth, check.interner, check.moved_loads),
    "regression-rows": (check.row_push,),
}
EXAMPLE_SHARDS = 5
# Coarse scheduling hints in worker seconds from one hosted run, never proof
# inputs. A missing or outdated name only affects balance.
PROOF_SECONDS = 12
RUNTIME_SECONDS = {
    "wb_i32": 160, "cc_needs_clone": 160, "wa_const": 130, "check_root_head": 120, "cc_region_width": 110,
    "cc_variable_prefix_frame": 160,
    "cc_relative_fields": 150, "cc_fixed_storage": 90, "cc_relative_tail_struct": 90, "check_float_constant_tree": 160, "check_literal_tree": 120,
    "check_bottom": 120, "check_literal_scalar": 120, "check_float_literal_tree": 300,
    "cc_word_byte": 110, "wa_add": 90, "cc_stage_kind": 90, "cg_const_integer": 70, "operation_array_operand": 60,
    "cc_number": 260, "cc_u64": 140, "cc_emit_local_field_store": 90, "cc_restore": 60, "cc_region_argument": 60, "cc_region_call": 60, "cc_type": 60, "cc_undef": 70,
    "cc_temporary_ref": 100, "cc_ref_temp": 40, "cc_ref_start": 40,
    "cc_self_relative_image": 60, "life_next_holder": 60, "wb_signed_op": 60, "expansion_query": 60,
    "check_align": 50, "wb_i64": 50, "life_next_local_holder": 50, "opt_mul_safe": 50, "life_next_live": 50,
    "wc_load": 40, "parse_trusted": 40, "cg_memo_write": 40, "cc_run_reference": 40, "parse_find_ns_alias":
    40, "gp_grow_opt_body_results": 30, "gp_grow_nodes": 30, "gp_grow_cg_calls": 30, "gp_grow_cc_edges": 30,
    "cg_scale_index": 30, "wc_store": 30, "operation_field_operand": 30, "cc_self_run": 30,
    "life_leaf_offered": 30, "cg_byte_record": 220, "cg_frame_owner": 60, "cg_record_image": 240, "gp_grow_cg_body_results": 30, "life_paged_get": 30,
    "token_ident_key": 30, "life_watch_decode_lsym": 30, "gp_grow_cg_symbol_ids": 20, "life_par_sr_get": 20,
    "cg_set": 20, "opt_pool_path": 20, "cc_match_bytes": 20, "cc_memo_prepare": 20, "cache_sp_i64": 20,
    "gp_grow_parse_idents": 20, "gp_grow_cg_scan_results": 20, "gp_grow_cg_reqs": 20, "gp_grow_u8": 20,
    "gp_grow_check_scope_column": 20, "cg_save": 20, "wb_slice_s": 20, "cc_split_match": 20, "cc_memo_set2":
    20, "check_numeric_value_type": 20, "cg_scan_patch": 20, "gp_grow_tokens": 20,
    "gp_grow_opt_fact_deltas": 20, "gp_grow_cc_results": 20, "gp_grow_opt_proofs": 20, "gp_grow_cc_names":
    20, "cg_get": 20, "parse_at_const_assert": 20, "lin_var_named": 20, "life_assume_hash": 20, "life_field_killed": 20, "life_isl_enc_cls_ord": 30,
    "life_isl_can_decode_root": 30, "life_push_future": 90, "push_instantiation": 90,
    "check_constant_wrap": 20, "cg_decl_diverges": 20, "cg_allocator_body": 40, "cg_float_wrap_body": 40,
    "cg_header_publish_body": 40, "cg_prefix_mapping_body": 40, "cg_resolver_body": 40, "gp_grow_parse_imports": 20,
    "gp_grow_cg_scan_patches": 20, "gp_grow_cg_fixups": 20, "gp_grow_opt_u8": 20, "gp_grow_opt_i32": 20,
    "cg_tee": 20, "wb_slice_u": 20, "cg_vector_offset": 20, "life_leaf_offered_in": 20,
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
