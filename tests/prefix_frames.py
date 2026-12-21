"""Opt-in frame checks for cg_prefix_mapping_body on an existing -O2 coverage archive."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from trusted import bend, capture, kernel, layout, modulecheck, reference, syntax, wasm
from trusted.contracts import unique_keys
from trusted.specializations import checked_json

ROOT_NAME = "cg_prefix_mapping_body"
MODULE_SHA = "a988dda4a74e39ffaa13650d9797d09d93a3e5e07f955a4fba3d4cee7f698e74"


def manifest(path, expected):
    original = path.read_bytes()
    if expected is not None:
        modulecheck.same(kernel.digest(original), expected, "module.json")
    archive = json.loads(original, object_pairs_hook=unique_keys)
    assert archive["format"] == modulecheck.TREE_FORMAT and archive["wasm"] is True
    assert type(archive["complete"]) is bool and archive["optimization"] == 2
    assert archive["flags"] == ["--library", "-O2", "--check", "--dump-ir"]
    assert archive["goosew"]["version"] == "goose-to-wasm v2026.6-2 (Goose v2026.6)"
    assert archive["wasm_sha256"] == MODULE_SHA
    tree = Path(archive["tree"])
    assert tree.name == "selfhost" and archive["source"] == str(tree / "main.goose")
    # Use the offline inventory check. It reconstructs the declaration list,
    # receipt bindings and optimized indices without invoking the compiler.
    rebuilt = modulecheck.inventory(path.parent, True, tree, archive["complete"])
    modulecheck.same(archive, rebuilt, "module.json")
    print("Verified coverage manifest", kernel.digest(original))
    return archive, original


def sources(archive, checkout):
    # Archived names are IR labels only. The build may have used a copy
    # of stdlib installed next to goosew. Read only the supplied checkout.
    root = Path(archive["tree"]).parent
    data = {}
    for i, (label, sha) in enumerate(archive["sources_sha256"].items()):
        old = Path(label)
        if old.parent.name == "stdlib":
            relative = Path("stdlib") / old.name
        else:
            relative = old.relative_to(root)
            assert relative.parts[0] in ("native", "selfhost") and ".." not in relative.parts
        data[i] = (checkout / relative).read_bytes()
        modulecheck.same(kernel.digest(data[i]), sha, str(relative))
    return data


def projected(folder, archive, checkout):
    data = sources(archive, checkout)
    labels = list(archive["sources_sha256"])
    src = Path(archive["tree"]) / "codegen.goose"
    encoder = src.with_name("wasm.goose")
    assert kernel.digest(data[labels.index(str(src))]) == "b7ce0b986dd41386ff7c3f6d1a2e24e905c44e6bdb859a5b287788c4d5afc4fb"
    assert kernel.digest(data[labels.index(str(encoder))]) == "5235cbb2907f7a9a17b9e7af23fe9f32e78196ace7b93cb02a2fd6afb024898f"
    raw = (folder / "Module.wasm").read_bytes()
    modulecheck.same(kernel.digest(raw), archive["wasm_sha256"], "Module.wasm")
    binary = layout.layout(raw)
    ir = checked_json(folder / "Checked.json", archive["ir_sha256"])
    stats = checked_json(folder / "Stats.json", archive["stats_sha256"])
    assert ir["sources"] == labels and ir["pointer_bytes"] == 4
    indices = layout.checked_indices(ir, binary, stats)
    select = capture.Selector(ir)
    for name, file, root, index in [(ROOT_NAME, src, 494738, 2067), ("wa_load", src, 466749, 1901),
                                    ("wb_u", encoder, 631310, 2505)]:
        assert select.select(name, None, labels.index(str(file)))["id"] == root and indices[root] == index
    captured = select.capture(ROOT_NAME, None, labels.index(str(src)))
    target = wasm.decode(ir, captured, src, indices, binary)
    meta = target.metadata
    rows = captured.checked_rows
    syntax.check_syntax(captured.evidence, rows, {i: data[i] for i in syntax.indices(rows)}, meta)
    kernel.audit_layout(raw, meta, captured.evidence["functions"])
    assert meta["scratch_bytes"] == wasm.frame_reservation(target.bodies, 2067) == 192
    assert meta["frame_limits"] == 1 and meta["spare_bytes"] == 353
    assert set(target.bodies) == {2067, 1899, 1901, 2505, 3068, 3069}
    assert [(g["name"], g["address"]) for g in captured.globals] == [("cg_wide", 23118)]
    print("Checked source, IR, layout and", len(meta["calls"]), "calls in the optimized quote")
    return raw, captured, target


def check(folder, archive, checkout, work):
    raw, cap, target = projected(folder, archive, checkout)
    meta = target.metadata
    modules = cap.modules()
    subprocess.run(["node", HERE / "prefix_frames.mjs"], input=raw, check=True)
    for src in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(src, work / src.name)
    shutil.copyfile(HERE / "PrefixFrames.bend", work / "PrefixFrames.bend")

    # Only quote the machine and its structural obligations here. The selected
    # transitions in PrefixFrames have no whole-writer execution verdict.
    (work / "Capture.bend").write_text(modules["Capture.bend"])
    defs = target.modules(cap)[0]
    prefix = """import Base
import ./Wasm.bend as W
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Store.bend as Store
import ./Capture.bend as C
import ./Encode.bend as E

"""
    (work / "Target.bend").write_text(prefix + defs[defs.index("def callee3069()"):defs.index("law execution:")])
    (work / "Verify.bend").write_text("import Base\nimport ./PrefixFrames.bend as P\n")
    env = dict(os.environ)
    command = bend.command("bend", work, env)
    subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    book = (work / "Proof.bendtt").read_text()
    evidence = json.loads(modules["capture.json"])
    sig = {k: getattr(cap, k) for k in ("parameters", "results", "memory", "reference", "globals", "writer")}
    kernel.audit_tree(book, modules["Capture.bend"], evidence["functions"])
    kernel.audit_inputs(book, sig, evidence, ROOT_NAME, meta)
    kernel.audit_encoding(book, raw, meta)
    kernel.audit_links(book, raw, meta)
    kernel.audit_scratch(book, meta["scratch_bytes"])
    for n in (160, 168, 184, 191, 193):
        try:
            kernel.audit_scratch(book, n)
        except ValueError as error:
            assert str(error) == "scratch reservation differs from the BendTT theorem"
        else:
            raise AssertionError(f"accepted reservation {n}")
    terms = reference.declarations(book)
    for name in ("depths", "middle", "inner", "local", "selected", "prepared", "direct_reserved",
                 "direct_fit", "direct_short", "selected_load", "synthetic_fit", "synthetic_short",
                 "restore_outer", "middle_fit", "middle_short", "middle_at_191",
                 "boundary", "invalid_alias_restore"):
        assert "PrefixFrames_3a_" + name.replace("_", "__") in terms, name
    assert f"Target_3a_limits : {{(Encode_3a_limits +Target_3a_code) == {kernel.nat(1)} : Nat}} =" in book.splitlines()
    kernel.kernel_check(work)
    print("BendTT and reference audit", reference.audit(work, book, target=True, contracts=False))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path, help="existing default -O2 coverage module.json")
    parser.add_argument("--checkout", type=Path, required=True, help="pinned goose-to-wasm checkout")
    parser.add_argument("--expect-manifest", help="independently recorded SHA-256 of module.json")
    args = parser.parse_args()
    archive, original = manifest(args.module, args.expect_manifest)
    with tempfile.TemporaryDirectory() as temp:
        check(args.module.parent, archive, args.checkout, Path(temp))
    modulecheck.same(args.module.read_bytes(), original, "unchanged module.json")
    print("Static reservation 192, direct 168/167, short offset 184/183, synthetic offset 128 at 192/191")
