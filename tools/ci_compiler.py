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
SHARDS = 9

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


def cost(name):
    return 6 if name in SLOW else 3 if name in MEDIUM else 1


def balance(names, shards, cost):
    """Assign the most expensive names first, each to the lightest group."""
    loads = [0] * shards
    owner = {}
    for name in sorted(names, key=cost, reverse=True):
        i = min(range(shards), key=loads.__getitem__)
        loads[i] += cost(name)
        owner[name] = i
    return owner


def plan():
    requests = cli.read_plan(ROOT / "examples/compiler.json", GOOSE / "selfhost/main.goose")
    names = [r.function for r in requests]
    if len(set(names)) != len(names) or len(names) < SHARDS:
        raise ValueError("expected a nonempty partition of unique compiler names")
    # Materialize in original proof-plan order.
    owner = balance(names, SHARDS, cost)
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
        path, index, samples = join(parts, folder, tree, requests, extracted)
        del extracted
    with ci_timing.phase("compiler-self-build-programs"):
        report = cli.finish_compiler(goosew, runner, tree, requests, 2, path, index, samples,
                                     libraries, None, True, parallel=True)

    # Snapshot the outer report and linked module just as manifest.load_archive does.
    # All local CLI invocations still perform the entire replay on one machine.
    with ci_timing.phase("compiler-report-replay"):
        snapshots = {file: file.read_bytes() for file in (report, path)}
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
    summary = manifest.summarize(folder, index, saved["calls"], "full")
    (BUILD / "ci/manifest.json").write_text(json.dumps(summary, indent=2) + "\n")
    subprocess.run(["bash", "tools/ci_serial.sh", "parallel-coverage", report], check=True)
    if any(file.read_bytes() != data for file, data in snapshots.items()):
        raise ValueError("receipt changed during coverage checks")
