"""Revisit the original #159 callers on a pinned compiler archive.

Use python3 tests/guarded_callers.py PATH [--replay] [--first-stop NAME].
PATH is module.json or a directory containing Checked.json, Stats.json
and Module.wasm. A raw directory supplies no evidence of completed proofs.
Only --replay runs the full current replay, including --check-group.
A wtime survey of a module requires --replay. Raw projections earn no receipts.

To recover this sample from #140, use git archive for trusted/ and tools/
at each revision and tools.manifest.diagnose on the same 2ac9298 checked
tables. From modulecheck.declarations(ir, Path(ir["sources"][0]).parent)
keep the roots first blocked by cc_size_class at e5c74f8. Retain the ones
still blocked at 6eeb6c3, then those reporting "branch falls through" at
096a491. Keep their names fixed when measuring newer projections.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import extractor as native, manifest
from trusted import capture, layout, modulecheck, wasm
from trusted.contracts import unique_keys
from trusted.kernel import VERDICT, digest

# Group by the first blocking declaration in 096a491, not by current errors.
SAMPLE = {
    "cc_self_relative_image": """
        cc_stage_kind cc_exit_staged cc_simple_store cc_load cc_run_reference_owner
        cc_convert cc_binary_values cc_run_append_ordinal cc_image_run_array cc_image_record
        cc_image_extend cc_self_relative_image cc_self_run cc_run_reference cc_render_unbounded_image""",
    "cc_flat_relative_image": """
        cc_image_array cc_render_type cc_render_value cc_bounded_relative_image cc_flat_relative_image
        cc_flat_image_reference cc_flat_image_abi_pending cc_image_constructible""",
    "cc_relative_tail_struct": "cc_relative_tail_struct cc_relative_tail_prefix_bytes",
    "cc_variable_prefix_frame": "cc_variable_prefix_frame",
}


def goose(checked, name, root, command):
    # Run independently even when Python rejects the same declaration.
    # An expected unsupported construct exits 1 with a gooxedo diagnostic.
    with checked.open("rb") as source:
        run = subprocess.run([*command, name, str(root)], stdin=source, capture_output=True, timeout=90)
    if run.returncode == 1 and run.stderr.startswith(b"gooxedo: "):
        return None, run.stderr.decode().strip().removeprefix("gooxedo: ")
    run.check_returncode()
    if b"\ndef run(" not in run.stdout or b"\0" in run.stdout:
        raise ValueError(f"missing or multiple Goose models for {name}")
    return run.stdout, None


def evidence(folder, entry, row, model, projected, target, archive):
    root, name = row["root"], row["function"]
    member = modulecheck.member(folder, root)
    data = member.read_bytes()
    same = modulecheck.same
    same(digest(data), entry["receipt_sha256"], name)
    same(entry["function"], name, "member declaration")
    receipt = json.loads(data, object_pairs_hook=unique_keys)
    same((receipt["function"], receipt["ir_sha256"], receipt["verdict"]),
         (name, archive["ir_sha256"], VERDICT), "member identity")
    same(receipt.get("extractor_sha256"), archive["extractor_sha256"], "member extractor_sha256")
    artifacts = receipt["artifacts_sha256"]

    def read(file):
        content = (member.parent / file).read_bytes()
        same(digest(content), artifacts[file], file)
        return content

    if model is None or projected is None or "certified" not in receipt["checks"]:
        raise ValueError(f"receipt without matching projections for {name}")
    same(model, read("Model.bend"), "Goose model")
    same(json.loads(json.dumps(projected.evidence)), json.loads(read("capture.json")), "capture")
    same(projected.modules()["Capture.bend"].encode(), read("Capture.bend"), "checked input")
    read("Proof.bendtt")
    row["receipt_sha256"] = entry["receipt_sha256"]
    row["source_receipt"] = True
    if "compiled" in receipt["checks"]:
        same(artifacts["Module.wasm"], archive["wasm_sha256"], "compiled module")
        if target is None:
            raise ValueError(f"failed decode for compiled member {name}")
        same(target.metadata["function_index"], row["index"], "compiled index")
        flags = ["--library", "-O2", *modulecheck.hosted_flags(modulecheck.hosted_pages(archive["flags"]))]
        same(archive["flags"], [*flags, "--check", "--dump-ir"], "compiler flags")
        same(receipt["wasm"], {**target.metadata, "optimization": 2, "flags": flags}, "compiled body")
        program, _ = target.modules(projected, manual="BACKEND.bend" in artifacts)
        same(program.encode(), read("Target.bend"), "decoded program")
        row["wasm_receipt"] = True


def survey(path, replay=False, *, first_stop=None):
    if not path.is_dir() and (not path.is_file() or path.name != "module.json"):
        raise ValueError("expected module.json or a compiler archive directory")
    folder = path if path.is_dir() else path.parent
    module = folder / "module.json"
    archive, members = None, {}
    if module.exists():
        original = module.read_bytes()
        archive = json.loads(original, object_pairs_hook=unique_keys)
        if archive["format"] not in (modulecheck.TREE_FORMAT, modulecheck.FORMAT):
            raise ValueError("expected module.json")
        if archive["optimization"] != 2:
            raise ValueError("expected -O2 compiler module")
        members = {entry["root"]: entry for entry in archive["functions"]}
        modulecheck.same(len(members), len(archive["functions"]), "duplicate member")
    elif replay:
        raise ValueError("full replay requires module.json")

    def read(file, key):
        data = (folder / file).read_bytes()
        if archive is not None:
            modulecheck.same(digest(data), archive[key], file)
        return data

    checked = folder / "Checked.json"
    raw = read("Checked.json", "ir_sha256")
    sha = digest(raw)
    command = native.command(len(raw))
    subprocess.run(["make", "-s", command[0].relative_to(ROOT)], cwd=ROOT, check=True, stdout=sys.stderr)
    extractor = digest(command[0].read_bytes())
    if archive is not None:
        modulecheck.same(extractor, archive.get("extractor_sha256"), "module extractor_sha256")
        if native.selected() != native.DEFAULT and not replay:
            raise ValueError(f"{native.selected()} module survey requires --replay")
        if replay:
            subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-group"],
                           check=True, stdout=sys.stderr)
            modulecheck.same(original, module.read_bytes(), "module changed during replay")
    ir = json.loads(raw)
    del raw
    code = read("Module.wasm", "wasm_sha256")
    binary = layout.layout(code)
    indices = layout.checked_indices(ir, binary, json.loads(read("Stats.json", "stats_sha256")))
    sources = {i: Path(file).read_bytes() for i, file in enumerate(ir["sources"])}
    if archive is not None:
        for i, file in enumerate(ir["sources"]):
            modulecheck.same(digest(sources[i]), archive["sources_sha256"][file], file)
    declarations = modulecheck.declarations(ir, Path(ir["sources"][0]).parent)
    rows = {}
    groups = SAMPLE if first_stop is None else {first_stop: SAMPLE[first_stop]}
    for former, group in groups.items():
        for name in group.split():
            if name in rows:
                raise ValueError(f"duplicate caller {name}")
            root, = (i for i, (n, _, _) in declarations.items() if n == name)
            source = Path(ir["sources"][declarations[root][2]])
            failure, at = manifest.diagnose(ir, root, sources)
            blocker = ir["tokens"][ir["nodes"][at]["token"]]["text"] if at is not None else None
            model, rejected = goose(checked, name, root, command)
            projected = target = None
            error = None
            if failure is None:
                projected = capture.capture_root(ir, root)
                try:
                    target = wasm.decode(ir, projected, source, indices, binary)
                except ValueError as exc:
                    error = str(exc)
            row = dict(function=name, root=root, module=source.name, index=indices[root],
                       previous=former, blocker=blocker, python_error=failure, goose_error=rejected,
                       decode_error=error, python=failure is None, goose=model is not None,
                       both=failure is None and model is not None, decoded=target is not None,
                       source_receipt=False, wasm_receipt=False, full_replay=False)
            if root in members:
                evidence(folder, members[root], row, model, projected, target, archive)
                row["full_replay"] = replay
            rows[name] = row
    modulecheck.same(digest(command[0].read_bytes()), extractor, "extractor changed during survey")
    modulecheck.same(digest(checked.read_bytes()), sha, "checked IR changed during survey")
    stages = ("python", "goose", "both", "decoded", "source_receipt", "wasm_receipt", "full_replay")
    counts = {key: sum(r[key] for r in rows.values()) for key in stages}
    blockers = Counter(r["blocker"] for r in rows.values() if r["blocker"])
    # Keep the full location in each function row, and group by reason here.
    python = Counter(r["python_error"] for r in rows.values() if r["python_error"])
    diagnostics = Counter(r["goose_error"].split(": ", 1)[-1] for r in rows.values() if r["goose_error"])
    decoding = Counter(r["decode_error"] for r in rows.values() if r["decode_error"])
    return dict(ir_sha256=sha, wasm_sha256=digest(code), extractor_sha256=extractor, module=archive is not None,
                replay=replay, surveyed=len(rows), counts=counts, python_blockers=blockers,
                python_rejections=python, goose_rejections=diagnostics, decode_rejections=decoding,
                functions=list(rows.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--replay", action="store_true",
                        help="first replay module.json with --require-current --check-group")
    parser.add_argument("--first-stop", choices=SAMPLE, help="limit the survey to one historical caller group")
    args = parser.parse_args()
    print(json.dumps(survey(args.path, args.replay, first_stop=args.first_stop), indent=2))
