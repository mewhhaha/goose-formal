"""Partition only the independent member work of the hosted compiler check."""

from collections import Counter
import json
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
SHARDS = 8
IDENTITY = ("format", "tree", "complete", "source", "sources_sha256", "ir_sha256", "flags", "optimization",
            "wasm", "wasm_sha256", "goosew", "extractor_sha256", "bend", "bendtt")


def plan():
    requests = cli.read_plan(ROOT / "examples/compiler.json", GOOSE / "selfhost/main.goose")
    names = [r.function for r in requests]
    if len(set(names)) != len(names) or len(names) < SHARDS:
        raise ValueError("expected a nonempty partition of unique compiler names")
    return {f"compiler-{i + 1}": names[i::SHARDS] for i in range(SHARDS)}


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


def join(parts, folder, tree):
    expected = plan()
    if parts.keys() != expected.keys():
        raise ValueError("wrong compiler shard set")
    entries = []
    for name, (result, source) in parts.items():
        validate(expected[name], result)
        ci_members.restore(source / "members", folder, result["entries"])
        entries.extend(result["entries"])
    path, index = cli.index_batch(folder, True, tree, False, False, False)
    cli.compare(cli.identify("bend", "version", "bend 2.0.41")[1], index["bend"], "Bend")
    cli.compare({"sha256": digest(cli.kernel_path().read_bytes())}, index["bendtt"], "BendTT")
    for result, _ in parts.values():
        cli.compare(identity(index), result["identity"], "full compiler inputs")
    order = lambda entry: entry["root"]
    cli.compare(sorted(entries, key=order), sorted(index["functions"], key=order), "combined inventory")
    return path, index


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
        samples = cli.compiler_samples(folder, extracted, 2)
        path, index = join(parts, folder, tree)
        match_replay(folder, index["functions"], requests, extracted)
        del extracted
    with ci_timing.phase("compiler-self-build-programs"):
        report = cli.finish_compiler(goosew, runner, tree, requests, 2, path, index, samples,
                                     libraries, None, True)

    # Snapshot the outer report and linked module just as manifest.load_archive does.
    # All local CLI invocations still perform the entire replay on one machine.
    with ci_timing.phase("compiler-report-replay"):
        snapshots = {file: file.read_bytes() for file in (report, path)}
        saved = json.loads(snapshots[report], object_pairs_hook=unique_keys)
        cli.compare(modulecheck.COMPILER_REPORT, saved["format"], "compiler report format")
        inputs = cli.compiler_report_inputs(saved, GOOSE)
        cli.compare((path, index, requests), inputs[:3], "linked compiler")
        cli.rebuild_inventory(path, index)
        fresh = cli.extract_many(source, requests, 2, library=True, hosted_pages=modulecheck.SELFHOST_PAGES)
        match_replay(folder, index["functions"], requests, fresh)
        cli.finish_compiler_replay(saved, inputs, fresh)
        if any(file.read_bytes() != data for file, data in snapshots.items()):
            raise ValueError("receipt changed during replay")
    summary = manifest.summarize(folder, index, saved["calls"], "full")
    (BUILD / "ci/manifest.json").write_text(json.dumps(summary, indent=2) + "\n")
    subprocess.run(["bash", "tools/ci_serial.sh", "coverage", report], check=True)
