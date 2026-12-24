"""Checks for cc_stage_kind.

A member receipt gets the rejection controls and the runtime cases below.
The command line runs the opt-in witnesses on both pinned -O2 modules.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_wasm, separated
from prefix_frames import HERE, ROOT, manifest, sources
from recursive_wasm import reject
from tools import extractor
from trusted import bend, capture, contracts, kernel, layout, modulecheck, reference, syntax, wasm
from trusted.specializations import checked_json

NAME = "cc_stage_kind"
ROOT_ID = 639234
INDEX = 2568
PAGE_SHA = "573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7"
BODY_SHA = "7fb7c30dd7f94d6df2ed745376bfdaf034f27cc2340dd0286be9fc3fb2d175b1"


def project(folder, archive, files, profiles):
    ir = checked_json(folder / "Checked.json", archive["ir_sha256"])
    stats = checked_json(folder / "Stats.json", archive["stats_sha256"])
    assert ir["sources"] == list(archive["sources_sha256"]) and ir["pointer_bytes"] == 4
    src = Path(archive["tree"]) / "codegen_c.goose"
    select = capture.Selector(ir)
    cap = select.capture(NAME, None, ir["sources"].index(str(src)))
    assert cap.evidence["root"] == ROOT_ID
    targets = []
    for raw in profiles:
        binary = layout.layout(raw)
        ids = layout.checked_indices(ir, binary, stats)
        assert ids[ROOT_ID] == INDEX
        target = wasm.decode(ir, cap, src, ids, binary)
        meta = target.metadata
        syntax.check_syntax(cap.evidence, cap.checked_rows, files, meta)
        layout.audit_layout(raw, meta, cap.evidence["functions"])
        assert meta["nested"] == [2797, 2799] and meta["scan"] == 2800
        reader, signature, _ = binary.body(INDEX)
        assert signature == (b"\x7f\x7e", b"\x7e") and kernel.digest(reader.data) == BODY_SHA
        bodies = {n: binary.body(n)[0].data for n in target.bodies}
        quote = target.modules(cap, manual=True)[0]
        if targets:
            assert bodies == first and quote == program
        else:
            first, program = bodies, quote
        targets.append(meta)
    print("Checked both profiles, root", ROOT_ID, "Wasm", INDEX, "body", BODY_SHA)
    return cap, targets, program


def conditions():
    # Reuse all nine conditions from the three existing call contracts.
    # Requiring layout up front is sufficient even when a positive self
    # hit means the caller will skip the size query.
    rules = {}
    for example in ("self_run", "size_class", "image_type"):
        path = ROOT / "examples" / "memo" / example / "conditions.json"
        for rule in json.loads(path.read_bytes(), object_pairs_hook=contracts.unique_keys):
            assert rules.setdefault(rule["function"], rule) == rule

    def at_key(expr):
        if isinstance(expr, list):
            return [at_key(v) for v in expr]
        return "type_id" if expr == "id" else expr

    table = ["field", "p", "types"]
    element = ["cell", table, "id", "element"]
    kind = ["cell", table, "id", "kind"]
    mode = ["cell", table, "id", "array_kind"]
    outside = ["||", ["negative", "id"], ["signed>=", "id", ["len", table]]]
    grow = ["&&", ["==", kind, 5], ["||", ["==", mode, 3], ["==", mode, 4]]]
    size = ["with-key", "id", element, rules["cc_size_class"]["requires"]]
    checked = ["&&", rules["cc_self_run"]["requires"], size]
    entry = ["||", outside, ["if", grow, checked, rules["cc_image_type"]["requires"]]]
    return [{"function": NAME, "requires": at_key(entry)}, *rules.values()]


def audit_conditions(book, cap, rules):
    def parse():
        return contracts.parse_contracts(json.dumps(rules).encode(), cap.evidence)

    params = (book, kernel.contract_nat, kernel.constructor)
    parse().audit(*params)
    # Redirect just the second query to the parent key or the wrong field.
    guard = rules[0]["requires"][2][2]
    binding = guard[2]
    cell = ["cell", ["field", "p", "types"], "type_id", "element"]
    assert binding[:3] == ["with-key", "type_id", cell]
    for wrong in (binding[3], ["with-key", "type_id", [*cell[:3], "kind"], binding[3]]):
        guard[2] = wrong
        reject("unexpected entry definition", parse().audit, *params)
    guard[2] = binding
    print("Rejected omitted and redirected size preconditions")


def selections(body, sources, book):
    rows = body.checked_rows
    ir = {k: {n["id"]: n for n in rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    root = body.evidence["root"]
    assert root == ROOT_ID and body.evidence["function"] == NAME
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    nodes = ir["nodes"]

    def project(*edits):
        changed = nodes.copy()
        for i, field, value in edits:
            assert changed[i][field] != value
            changed[i] = {**changed[i], field: value}
        return capture.capture_root({**ir, "nodes": separated(changed, root)}, root)

    def tree(member):
        return member.modules()["Capture.bend"].split("def tree()")[1].split("def inputs(")[0]

    # Each edit still projects. Check the new caller against the original source.
    original = tree(body)
    mismatch = "cc_stage_kind differs from checked syntax"

    def reject_tree(variant):
        # Even if the edit removed a callee, keep the original traversal
        # signatures here and challenge just the replacement caller tree.
        quote = body.modules()["Capture.bend"]
        assert quote.count(original) == 1 and tree(variant) != original
        reject("captured tree differs from BendTT", kernel.audit_tree, book,
               quote.replace(original, tree(variant)), body.evidence["functions"])

    for edits in (
        [(639266, "right", 639272)],                           # omit A_GROW
        [(639273, "right", 639265)],                           # omit A_GROWSHRINK
        [(639282, "next", 639285)],                            # size of type_id instead of element
        [(639291, "left", 639290), (639291, "right", 639280)],  # size before self-run
        [(639295, "left", 639280)],                            # drop the size query
        [(639298, "next", 639308)],                            # skip the image query
        [(639248, "first", 639296)],                           # return 1 for a negative key
        [(639305, "first", 639296)],                           # return 1 for an image
    ):
        variant = project(*edits)
        reject_tree(variant)
        reject(mismatch, syntax.check_syntax, variant.evidence, variant.checked_rows, sources)

    # A same-typed local cannot stand for type_id, and the caller cannot
    # borrow the receiver binding from cc_self_run's frame.
    stale = project((639279, "symbol", nodes[639252]["symbol"]))
    reject_tree(stale)
    reject("resolves to a different binding", syntax.check_syntax, stale.evidence, stale.checked_rows, sources)
    reject("receiver update outside a binding", project, (639282, "symbol", nodes[713223]["symbol"]))

    # Remove only the grouping. All captured tokens retain their spellings
    # and byte offsets, but the second grow tag now bypasses TY_ARRAY.
    module = body.evidence["functions"][0]["source"]
    group = b"(p.types[type_id].array_kind == A_GROW || p.types[type_id].array_kind == A_GROWSHRINK)"
    assert sources[module].count(group) == 1
    changed = sources[module].replace(group, b" " + group[1:-1] + b" ")
    reject(mismatch, syntax.check_syntax, body.evidence, body.checked_rows, {**sources, module: changed})
    print("Rejected changed stage guards, keys, calls, returns, bindings and source grouping")


# Each same-length edit has an independently specified different result or
# memory effect. The scan edit drops a false memo write without changing the
# Boolean. Use only copies, and never replace a body in either input file.
EDITS = (
    (INDEX, "grow fixed", "420351", "420451", 0, [[9, 4]]),
    (INDEX, "shrink fixed skips self", "420451", "420351", 0, [[10, 4]]),
    (INDEX, "positive self hit skips size", "10f115047f4101", "10f115047f4100", 1, []),
    (INDEX, "grow fixed", "29030010ed15", "1a200110ed15", 0, [[6, 16], [9, 3]]),
    (INDEX, "grow fixed", "10ed15420052", "10ed15420051", 0, [[6, 17]]),
    (INDEX, "variable array", "42022102", "42012102", 1, [[7, 8]]),
    # cc_self_run forwarding the parent leaves the scalar answer intact
    # but deposits the false memo on row 9 instead of its element, row 6.
    (2801, "grow fixed", "29030010f015", "1a200110f015", 1, [[6, 1], [9, 16]]),
    (2800, "grow fixed", "3602000b0b200321020c000b20020b",
     "1a1a010b0b200321020c000b20020b", 1, [[6, 1]]),
    # Keep the 1 -> 17 write but return the raw cached tag instead of
    # subtracting one, or change the caller's successful exit to zero.
    (2797, "two-row grow", "200841016bad2102", "200841006bad2102", 0, [[0, 17]]),
    (INDEX, "two-row grow", "420121020c01", "420021020c01", 0, [[0, 17]]),
    # A shallower branch runs the image call and writes row 1. Replacing
    # the final local.get 2 with i64.const 0 loses only the stage result.
    (INDEX, "two-row grow", "420121020c01", "420121020c00", 0, [[0, 17], [1, 4]]),
    (INDEX, "two-row grow", "0c000b20020b", "0c000b42000b", 0, [[0, 17]]),
    # Compare the image memo with code 1 instead of 2, or replace only
    # the successful caller result. Neither should write the receiver.
    (2798, "two-row image", "200341024621020c01", "200341014621020c01", 0, []),
    (INDEX, "two-row image", "420221020c01", "420021020c01", 0, []),
)


def runtime(raw, target, book, path):
    kernel.audit_encoding(book, raw, target)
    kernel.audit_links(book, raw, target)
    kernel.audit_scratch(book, 0)
    sites = {t["function_index"]: t for t in [target, *target["callees"]]}
    edits = []
    for site, case, old, new, result, changes in EDITS:
        meta = sites[site]
        start, end = meta["instruction_offset"], meta["end_offset"]
        body = raw[start:end]
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert body.count(before) == 1 and len(before) == len(after)
        altered = raw[:start] + body.replace(before, after) + raw[end:]
        audit = kernel.audit_encoding if site == INDEX else kernel.audit_links
        reject("Wasm instructions differ from the BendTT encoding theorem", audit, book, altered, target)
        edits.append([case, start + body.index(before), old, new, result, changes])
    data = dict(index=INDEX, digest=kernel.digest(raw), edits=edits)
    subprocess.run(["node", HERE / "stage_kind.mjs", path], input=json.dumps(data),
                   text=True, timeout=120, check=True)


def audit_class_one(terms):
    # Pin the answer and the entire returned table independently of the input.
    assert {"stored__size", "stored__replies", "stored__calls"} <= terms.keys()
    rows = f"(stored__rows {kernel.nat(18)})"
    expected = f"stage__class__one : (witness +{rows} +{kernel.nat(1)} +{kernel.nat(0)} +{rows}) ="
    modulecheck.same(terms["stage__class__one"].splitlines()[0], expected, "class-one result and rows")


def audit_fixed_image(terms):
    assert {"fixed__lookup", "fixed__calls"} <= terms.keys()
    for name, initial in (("fixed__miss", 17), ("fixed__hit", 21)):
        before = f"(fixed__rows {kernel.nat(initial)})"
        after = f"(fixed__rows {kernel.nat(21)})"
        expected = f"{name} : (witness +{before} +{kernel.nat(1)} +{kernel.nat(0)} +{after}) ="
        modulecheck.same(terms[name].splitlines()[0], expected, "fixed image result and rows")


def audit(cap, targets, profiles, paths, work, files, rules):
    book = (work / "Proof.bendtt").read_text()
    sig = {k: getattr(cap, k) for k in ("parameters", "results", "memory", "reference",
                                       "globals", "writer", "projected", "revision")}
    kernel.audit_tree(book, cap.modules()["Capture.bend"], cap.evidence["functions"])
    terms = reference.declarations(book)
    audit_class_one(terms)
    audit_fixed_image(terms)
    assert {"linked", "recheck", "miss", "grow", "shrink", "cached", "image", "missing",
            "cut", "reread", "changed", "stale",
            "kind__locals", "grow__locals", "link__scan", "forwarded", "delivered",
            "self__from__scan", "call__to__size", "grow__from__scan", "dropped", "lost__write",
            "scan__body", "scan__result", "grow__return", "GuardScanCode_3a_linked",
            "probe__hit", "cached__jump", "cached__body",
            "size__zero", "size__branch", "leave__grow", "grow__exit",
            "prepend", "bypass", "grow__stack",
            "stage__calls", "stage__frame", "self__frame", "scan__frame", "size__frame",
            "image__layer", "image__fields__frame", "image__calls", "image__frame",
            "grow__budget", "wrong__frame", "grow__machine",
            "image__cached", "image__read", "image__jump", "image__body", "image__true",
            "apply__image", "image__resume", "image__return", "image__modes", "image__blocks",
            "image__split", "image__join", "image__branch", "image__stack", "image__machine",
            "GuardScanExecution_3a_execute", "GuardIteration_3a_loop",
            "StageFrame_3a_stable", "StageFrame_3a_element", "StageFrame_3a_fallthrough"} <= terms.keys()
    print("Reference", reference.audit(work, book, target=True, contracts=True))
    audit_conditions(book, cap, rules)
    selections(cap, files, book)
    for raw, target, path in zip(profiles, targets, paths):
        kernel.audit_inputs(book, sig, cap.evidence, NAME, target)
        runtime(raw, target, book, path)


def execution(folder, record):
    # Re-encode each changed caller. One lemma reads the kind and mode tests
    # from the code, one the element load, and the link lemma fixes every exit.
    def edits(*codes):
        found = [(f"{case} {old}", old, new) for site, case, old, new, _, _ in EDITS if site == INDEX and old in codes]
        assert len(found) == len(codes)
        return found

    branches = [*edits("420351", "420451"), ("another kind", "420551", "420451")]
    element = [("count instead of element", "41086a410810fd17", "41106a410810fd17")]
    for goal, variants in (("StageChoice.machine", branches), ("StageMachine.reread", element),
                           ("StageCode.linked", edits("10ed15420052", "42022102", "0c000b20020b"))):
        reject_wasm(folder, record, variants, goal=goal, isolated=True)


def check_member(folder):
    record = json.loads((folder / "receipt.json").read_bytes(), object_pairs_hook=contracts.unique_keys)
    assert record["function"] == NAME and record["verdict"] == kernel.VERDICT
    assert Path(record["module"]).name == "codegen_c.goose"

    def read(name):
        data = (folder / name).read_bytes()
        assert kernel.digest(data) == record["artifacts_sha256"][name], name
        return data

    for name in ("CheckedRows.json", "Capture.bend"):
        read(name)
    target, raw, book = record["wasm"], read("Module.wasm"), read("Proof.bendtt").decode()
    files = {int(k): v.encode() for k, v in json.loads(read("Sources.json")).items()}
    assert target["optimization"] == 2 and target["function_index"] == INDEX
    assert target["nested"] == [2797, 2799] and target["scan"] == 2800
    capture.replay_rows(folder)
    _, _, body = checked_rows(folder)
    layout.audit_layout(raw, target, body.evidence["functions"])
    assert {"total", "certified", "execution", "compiled"} <= record["checks"].keys()
    # The plan must state exactly the preconditions of the existing calls.
    rules = conditions()
    assert json.loads(read("contracts.json")) == rules
    audit_conditions(book, body, rules)
    selections(body, files, book)
    runtime(raw, target, book, folder / "Module.wasm")
    execution(folder, record)


def check(args, archive, work):
    folder = args.module.parent
    paths = folder / "Module.wasm", args.page_wasm
    profiles = [path.read_bytes() for path in paths]
    assert [kernel.digest(raw) for raw in profiles] == [archive["wasm_sha256"], PAGE_SHA]
    files = sources(archive, args.checkout)
    cap, targets, program = project(folder, archive, files, profiles)
    rules = conditions()
    parsed = contracts.parse_contracts(json.dumps(rules).encode(), cap.evidence)
    assert len(parsed.scope["calls"]) == 9

    for src in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(src, work / src.name)
    shutil.copyfile(HERE / "StageKind.bend", work / "StageKind.bend")
    # Independently extract from the same checked bytes used for projection.
    ir = (folder / "Checked.json").read_bytes()
    assert kernel.digest(ir) == archive["ir_sha256"]
    command = extractor.command(len(ir))
    modulecheck.same(kernel.digest(command[0].read_bytes()), archive.get("extractor_sha256"),
                     "module extractor_sha256")
    model = subprocess.check_output([*command, NAME, str(ROOT_ID)], input=ir)
    modulecheck.same(kernel.digest(command[0].read_bytes()), archive.get("extractor_sha256"),
                     "module extractor_sha256")
    (work / "Model.bend").write_bytes(model)
    (work / "Capture.bend").write_text(cap.modules()["Capture.bend"])
    (work / "Requires.bend").write_text(parsed.program())
    # As in prefix_frames, quote the actual code, encoding and links for
    # a standalone test. No whole-body theorem, plan entry or receipt.
    (work / "Target.bend").write_text(program[:program.index("law execution:")])
    env = dict(os.environ)
    assert kernel.digest(Path(shutil.which("bend")).read_bytes()) == archive["bend"]["sha256"]
    command = bend.command("bend", work, env)
    subprocess.run([*command, "StageKind.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    assert kernel.digest(kernel.kernel_path().read_bytes()) == archive["bendtt"]["sha256"]
    kernel.kernel_check(work)
    print("BendTT checked stage witnesses, frame, links, reread, nested scan and framed grow and image returns",
          kernel.digest((work / "Proof.bendtt").read_bytes()))
    audit(cap, targets, profiles, paths, work, files, rules)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path, help="existing ordinary -O2 coverage module.json")
    parser.add_argument("--expect-manifest", required=True, help="recorded SHA-256 of module.json")
    parser.add_argument("--checkout", type=Path, required=True, help="pinned goose-to-wasm checkout")
    parser.add_argument("--page-wasm", type=Path, required=True, help="32768-page compiler profile Module.wasm")
    args = parser.parse_args()
    archive, original = manifest(args.module, args.expect_manifest)
    with tempfile.TemporaryDirectory() as temp:
        check(args, archive, Path(temp))
    assert args.module.read_bytes() == original
