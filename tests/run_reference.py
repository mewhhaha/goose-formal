"""Exercise a cc_run_reference -O2 member receipt and its two selected keys."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import guarded_layout as guards
from layouts import packed
from changes import checked_rows, reject_wasm, separated
from recursive_wasm import reject
from tools import layout_witness as L
from trusted import capture, contracts, kernel, layout, syntax


def plans(work):
    # Keep the existing array-to-struct decisions, ready hits and exact
    # memo changes. Add references after those rows so no indices move.
    runs = guards.plans(work)[guards.RUN]
    types, nodes, _, _ = guards.fixtures()
    cases = {}

    def reference(label, run="active_partial", *, kind=L.REF, length=-1, flags=0, missing=False):
        inner = runs[run]
        key = len(types)
        child = int(inner["key"])
        allowed = kind == L.REF and length < 0 and not flags & L.OPTIONAL
        if missing:
            assert not allowed
            # A wide index whose low word is a real, successful grow array.
            # cc_self_run would need a missing row if evaluated eagerly.
            child += 1 << 32
        types.append(dict(types[0], id=key, kind=kind, element=child, flags=flags, length_storage=length))
        cases[label] = dict(key=str(key), initial=inner["initial"],
                            result=inner["result"] if allowed else 0,
                            writes=inner["writes"] if allowed else [])

    for run in ("active", "stopped", "active_hit", "stopped_hit", "active_partial", "stopped_partial",
                "scalar", "wrong_kind", "variable", "shrink", "-1", str(-(1 << 63))):
        reference("child_" + run, run)
    reference("wrong_kind", kind=L.INT)
    reference("zero", length=0)
    reference("positive", length=1)
    reference("minimum", length=-(1 << 63))
    reference("optional", flags=L.OPTIONAL)
    reference("other_bit", flags=1)
    reference("skip_kind", kind=L.INT, missing=True)
    reference("skip_length", length=0, missing=True)
    reference("skip_flags", flags=L.OPTIONAL, missing=True)
    for key in (-1, -(1 << 63), int(cases["child_active"]["key"]) - (1 << 32)):
        cases[str(key)] = dict(key=str(key), initial=[], result=0, writes=[])
    packed(work, L.graph(types, nodes), nodes, set())
    return cases


# Only mutate copies. The same edits are checked first against the
# receipt's encoding theorems and then against independent return values
# and memory at runtime. Each names the case and its alternate outcome.
EDITS = (
    ("caller", "wrong_kind", "420751", "420351", "active"),              # TY_INT
    ("caller", "zero", "290300420053", "290300420057", "active"),        # <= 0
    ("caller", "minimum", "290300420053", "290300420054", "skipped"),    # unsigned <
    ("caller", "optional", "420283420051", "420183420051", "active"),    # wrong bit
    # Pass the parent id to cc_self_run instead of loading the element.
    ("caller", "child_active_partial", "29030010f115", "1a200110f115", "skipped"),
    # Drop the false scan arm's store operands. Same Boolean, missing memo update.
    ("scan", "child_stopped_partial", "3602000b0b200321020c000b20020b",
     "1a1a010b0b200321020c000b20020b", "skipped"),
)


def encodings(raw, caller, scan, proof):
    for site, case, old, new, _ in EDITS:
        target = {"caller": caller, "scan": scan}[site]
        start, end = target["instruction_offset"], target["end_offset"]
        body = raw[start:end]
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert body.count(before) == 1 and len(before) == len(after), case
        altered = raw[:start] + body.replace(before, after) + raw[end:]
        audit = kernel.audit_encoding if site == "caller" else kernel.audit_links
        reject("Wasm instructions differ from the BendTT encoding theorem", audit, proof, altered, caller)
    print("Rejected", len(EDITS), "changed Wasm encodings against BendTT")


def execution(folder, record):
    # Re-encode changed bodies and challenge the execution lemma itself,
    # independently of the receipt hash. Keep the instruction count and
    # call site fixed when selecting count instead of the element field.
    variants = [(name, old, new) for site, name, old, new, _ in EDITS
                if site == "caller" and name != "child_active_partial"]
    variants.append(("count instead of element", "41b40110fd1741086a410810fd17",
                     "41b40110fd1741106a410810fd17"))
    reject_wasm(folder, record, variants, goal="execute", isolated=True)


def runtime(module, digest, caller, scan):
    with tempfile.TemporaryDirectory(dir=guards.ROOT / "build") as tmp:
        config = dict(digest=digest, caller=caller, scan=scan, cases=plans(Path(tmp)), edits=EDITS)
        subprocess.run(["node", Path(__file__).with_suffix(".mjs"), module, tmp],
                       input=json.dumps(config), text=True, check=True, timeout=90)


def entry(raw, evidence, proof):
    rules = json.loads(raw, object_pairs_hook=contracts.unique_keys)
    audit = (proof, kernel.contract_nat, kernel.constructor)
    contracts.parse_contracts(raw, evidence).audit(*audit)
    # The first element selects the grow array. The second reads that
    # array's element, and must not re-use the reference or array key.
    outer = rules[0]["requires"][2][2]
    inner = outer[2][3][2][2][2]
    for guard, callee, name in ((outer, rules[1], "cc_self_run"),
                                (inner, rules[2], "cc_self_relative_image")):
        binding = guard[2]
        cell = ["cell", ["field", "p", "types"], "id", "element"]
        assert callee["function"] == name and binding == ["with-key", "id", cell, callee["requires"]]
        for change in (binding[3], ["with-key", "id", [*cell[:3], "kind"], binding[3]]):
            guard[2] = change
            variant = contracts.parse_contracts(json.dumps(rules).encode(), evidence)
            guard[2] = binding
            reject("unexpected entry definition", variant.audit, *audit)
    print("Rejected a missing and a redirected selection at both entry keys")


def selections(folder, sources, proof):
    ir, root, body = checked_rows(folder)
    assert root == 713264 and body.evidence["function"] == "cc_run_reference"
    nodes = ir["nodes"]
    original = body.modules()["Capture.bend"]
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    kernel.audit_tree(proof, original, body.evidence["functions"])

    # All four variants still project. Compare each new tree with the
    # original source bytes and independently with the checked BendTT book.
    for edits in (
        [(713281, "right", 713239)],                              # TY_ARRAY instead of TY_REF
        [(713290, "left", 713289), (713290, "right", 713287)],     # 0 < length_storage
        [(713298, "right", 713280)],                              # wrong mask
        [(713303, "next", 713306)],                               # pass id instead of element
    ):
        changed = nodes.copy()
        for i, field, value in edits:
            changed[i] = {**changed[i], field: value}
        variant = capture.capture_root({**ir, "nodes": separated(changed, root)}, root)
        quote = variant.modules()["Capture.bend"]
        assert quote.split("def tree()")[1] != original.split("def tree()")[1]
        reject("cc_run_reference differs from checked syntax", syntax.check_syntax,
               variant.evidence, variant.checked_rows, sources)
        reject("differs from BendTT", kernel.audit_tree, proof, quote, variant.evidence["functions"])
    print("Rejected four changed caller projections against both source and BendTT")


def check(path):
    folder = path if path.is_dir() else path.parent
    record = json.loads((folder / "receipt.json").read_bytes(), object_pairs_hook=contracts.unique_keys)
    assert record["function"] == "cc_run_reference" and record["verdict"] == kernel.VERDICT
    assert Path(record["module"]).name == "codegen_c_storage.goose"
    target = record["wasm"]
    assert target["optimization"] == 2 and target["function_index"] == 2802 and target["scan"] == 2800

    def read(name):
        data = (folder / name).read_bytes()
        assert kernel.digest(data) == record["artifacts_sha256"][name], name
        return data

    for name in ("CheckedRows.json", "Capture.bend"):
        read(name)
    evidence = json.loads(read("capture.json"))
    sources = {int(k): v.encode() for k, v in json.loads(read("Sources.json")).items()}
    raw = read("Module.wasm")
    proof = read("Proof.bendtt").decode()
    capture.replay_rows(folder)
    layout.audit_layout(raw, target, evidence["functions"])
    checks = record["checks"]
    assert {"total", "certified", "execution", "compiled"} <= checks.keys()
    assert kernel.audit_encoding(proof, raw, target) == checks["encoded_instructions_sha256"]
    assert kernel.audit_links(proof, raw, target) == checks["encoded_callees_sha256"]
    entry(read("contracts.json"), evidence, proof)
    selections(folder, sources, proof)
    scan, = (item for item in target["callees"] if item["function_index"] == target["scan"])
    encodings(raw, target, scan, proof)
    runtime(folder / "Module.wasm", record["artifacts_sha256"]["Module.wasm"], target, scan)
    execution(folder, record)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Path(sys.argv[1]))
