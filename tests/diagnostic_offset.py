"""Opt-in address and runtime checks for diag_edit_distance. Reuse an archived -O2 module."""
import argparse
import gc
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from prefix_frames import HERE, ROOT, manifest, sources
import diagnostic_rows
import diagnostic_query
import diagnostic_modular
import diagnostic_trip
import diagnostic_trip_sweep
import diagnostic_trip_columns
import diagnostic_trip_backend
import diagnostic_total
from decimal_initializer import reject
from trusted import bend, capture, kernel, layout, reference, syntax, wasm
from trusted.specializations import checked_json


def inputs(module, checkout, expected, rows, query=False):
    archive, original = manifest(module, expected)
    # Release the inventory's cyclic references before decoding the full IR again.
    gc.collect()
    files = sources(archive, checkout)
    folder = module.parent
    data = (folder / "Module.wasm").read_bytes()
    assert kernel.digest(data) == archive["wasm_sha256"]
    ir = checked_json(folder / "Checked.json", archive["ir_sha256"])
    stats = checked_json(folder / "Stats.json", archive["stats_sha256"])
    assert ir["sources"] == list(archive["sources_sha256"]) and ir["pointer_bytes"] == 4
    idx = ir["sources"].index(str(Path(archive["tree"]) / "checker.goose"))
    selector = capture.Selector(ir)
    binary = layout.layout(data)
    indices = layout.checked_indices(ir, binary, stats)
    for name, root, index in [("diag_edit_distance", 89472, 595), ("diag_lower_byte", 89451, 594)]:
        assert selector.select(name, None, idx)["id"] == root and indices[root] == index
    # Bind the row stride and all three initializers independently of the
    # displacement and the fill/copy constants in the compiled program.
    nodes, types = ir["nodes"], ir["types"]
    for i, (name, at) in enumerate([("prev2", 89541), ("prev", 89550), ("curr", 89559)]):
        decl = nodes[at]
        token = ir["tokens"][decl["token"]]
        assert (token["source"], token["line"], token["text"]) == (idx, 3508 + i, name)
        assert files[idx].splitlines()[3507 + i].strip() == f"var {name}: i64[65] = [0; 65];".encode()
        init = nodes[decl["right"]]
        assert decl["kind"] == 10 and init["id"] == at + 4 and init["kind"] == 25
        assert init["type_id"] == decl["type_id"]
        assert [nodes[init[k]]["integer"] for k in ("first", "right")] == [0, 65]
        row = types[decl["type_id"]]
        assert (row["element"], row["count"], row["size"], types[5]["size"]) == (5, 65, 520, 8)
    # The four calls are inlined at -O2. Check each symbol against the
    # independently projected and quoted standalone helper.
    calls = [node for node in nodes[89472:89803]
             if node["kind"] == 20 and ir["tokens"][node["token"]]["text"] == "diag_lower_byte"]
    assert [node["id"] for node in calls] == [89609, 89626, 89645, 89722]
    for node in calls:
        assert node["symbol"] == nodes[node["left"]]["symbol"] == nodes[89451]["symbol"]
    lower = selector.capture("diag_lower_byte", None, idx)
    helper = wasm.decode(ir, lower, Path(ir["sources"][idx]), indices, binary)
    syntax.check_syntax(lower.evidence, lower.checked_rows,
                        {i: files[i] for i in syntax.indices(lower.checked_rows)}, helper.metadata)
    kernel.audit_layout(data, helper.metadata, lower.evidence["functions"])
    if query:
        companion = diagnostic_query.projected(selector, ir, idx, indices, binary, files, data, folder, archive)
        if rows:
            companion = companion, diagnostic_rows.inline(lower, helper, ir, files)
    else:
        companion = diagnostic_rows.inline(lower, helper, ir, files) if rows else None
    assert module.read_bytes() == original
    return data, companion


def quote(data, *, runtime):
    binary = layout.layout(data)
    reader, sig, entry = binary.body(595)
    assert sig == (b"\x7e" * 3, b"\x7e") and entry["instruction_offset"] == 1502916
    resolve, abi, child = binary.body(3069)
    assert abi == (b"\x7f\x7f", b"\x7f")
    resolver = wasm.Body.read(resolve, None, [])
    calls = []

    def link(i):
        assert i == 3069
        calls.append([i, 2])
        return 2

    body = wasm.Body.read(reader, link, calls)
    code = body.instructions
    assert len(calls) == 45 and len(code) == 1979 and code.index(b"\x24\0") + 2 == 77
    assert code[77:93] == bytes.fromhex("230121162015211720154188046a2118")
    if runtime:
        subprocess.run(["node", HERE / "diagnostic_distance.mjs"], input=data, check=True)
        subprocess.run(["node", HERE / "diagnostic_offset.mjs"], input=code[85:91], check=True)
    prefix = wasm.Body.read(layout.Reader(code[:77] + b"\x0b"), None, [])
    prepare = wasm.Body.read(layout.Reader(code[77:90] + b"\x0b"), None, [])
    after = wasm.Body.read(layout.Reader(code[91:]), lambda _: 2, [])
    links = ", ".join(f"E.Link{{{wasm.groups(i)},{a}n,callee{i}()}}" for i, a in calls)
    target = f"""import Base
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Encode.bend as E

{resolver.declaration(3069)}

{body.declaration(None)}

law linkage:
  {{E.calls(code()) == [{links}] : List<&2,E.Binding>}}

def linkage():
  {{==}}

def scratch() -> {{E.scratch(code()) == {wasm.scratch_literal(3120)} : Nat}}:
  {{==}}

def limits() -> {{E.limits(code()) == 1n : Nat}}:
  {{==}}

def prefix() -> W.Code:
  {prefix.code}

def prepare() -> W.Code:
  {prepare.code}

def after() -> W.Code:
  {after.code}
"""
    return target, body, entry, calls, child


def prove(data, work, companion=None):
    target, body, entry, calls, child = quote(data, runtime=True)
    for stem in ("Bits", "Encode", "Goose", "Semantics", "Signed", "Wasm", "SelectedFlow", "CodeJoin",
                 "Positive", "Bounds", "Refine", "Arithmetic", "Residue", "SignedOrder", "SignedMath",
                 "Complement", "Groups", "Leb", "Mask", "Slices", "Threshold"):
        shutil.copyfile(ROOT / "src" / (stem + ".bend"), work / (stem + ".bend"))
    (work / "Target.bend").write_text(target)
    diagnostic_rows.allocation(work)
    for name in ("DiagnosticOffset.bend", "WordSpans.bend"):
        shutil.copyfile(HERE / name, work / name)
    (work / "Verify.bend").write_text(
        "import Base\nimport ./DiagnosticOffset.bend as D\nimport ./WordSpans.bend as Words\n")
    if companion:
        diagnostic_rows.attach(data, work, companion)
    env = dict(os.environ)
    command = bend.command("bend", work, env)
    subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    kernel.audit_encoding(book, data, entry)
    # Keep instruction lengths and types unchanged. Independently require
    # the exact local.get 21 and the displacement in the kernel statement.
    for pos, original, changed in [(86, 21, 22), (88, 0x88, 0x80)]:
        variant = bytearray(data)
        i = entry["instruction_offset"] + pos
        assert variant[i] == original
        variant[i] = changed
        reject("Wasm instructions differ from the BendTT encoding theorem",
               kernel.audit_encoding, book, variant, entry)
    kernel.audit_links(book, data, dict(entry, calls=calls, index_encoding="uleb2",
                                        callees=[dict(child, parameters=["i32", "i32"])]))
    kernel.audit_scratch(book, 3120)
    terms = reference.declarations(book)
    for name in ("split", "reached", "relative", "absolute", "correspondence", "prior_fits", "prior",
                 "past", "crosses", "unaligned", "scalar", "wrong_local", "displaced", "wrapping"):
        assert "DiagnosticOffset_3a_" + name.replace("_", "__") in terms, name
    for name in ("added", "cleared", "zero_word", "zero_stride", "zero_outside", "first", "last", "stride",
                 "adjacent", "missing", "newest", "split_load",
                 "split_store", "snapshot", "update_snapshot", "crosses", "truncated", "restored",
                 "exact", "skipped", "stalled", "excessive", "next_past", "inactive"):
        assert "WordSpans_3a_" + name.replace("_", "__") in terms, name
    print("BendTT and reference audit", reference.audit(work, book, target=True, contracts=False))
    if companion:
        diagnostic_rows.audit(data, book, companion)
        del book, terms
        diagnostic_rows.reject_changes(work, body)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--expect-manifest", required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--query", action="store_true",
                      help="check both source readers, row updates and the optimized empty-input paths")
    mode.add_argument("--modular", action="store_true",
                      help="check the execution-side source translation for all inputs and moduli")
    mode.add_argument("--initializers", action="store_true",
                      help="check the three fills and copies under the actual loop schedule")
    mode.add_argument("--sweeps", action="store_true",
                      help="relate optimized seeding and rotation to their modular source loops")
    mode.add_argument("--columns", action="store_true",
                      help="relate optimized column updates to their modular source loop")
    mode.add_argument("--optimized", type=Path, metavar="DIR",
                      help="write the optimized proof to DIR, verify it and replay its receipt")
    mode.add_argument("--source", type=Path, metavar="DIR",
                      help="write the source proof to DIR, verify it and replay its receipt")
    mode.add_argument("--rows", action="store_true", help="check the optimized row fragments and re-encode mutations")
    args = parser.parse_args()
    coupled = args.sweeps or args.columns or args.optimized is not None
    query = args.query or args.modular or args.initializers or coupled or args.source is not None
    data, companion = inputs(args.module.resolve(), args.checkout, args.expect_manifest, args.rows or coupled, query)
    gc.collect()
    with tempfile.TemporaryDirectory() as work:
        if args.optimized is not None:
            diagnostic_trip_backend.prove(Path(work), data, *companion, quote(data, runtime=True)[0],
                                          args.checkout, args.optimized)
        elif args.source is not None:
            diagnostic_total.prove(Path(work), companion, args.checkout, args.source)
        elif args.initializers:
            diagnostic_trip.prove(Path(work), data, companion, quote(data, runtime=False)[0])
        elif args.columns:
            diagnostic_trip_columns.prove(Path(work), data, *companion, quote(data, runtime=False)[0])
        elif args.sweeps:
            diagnostic_trip_sweep.prove(Path(work), data, *companion, quote(data, runtime=False)[0])
        elif args.modular:
            diagnostic_modular.prove(Path(work), companion)
        elif args.query:
            diagnostic_query.prove(data, Path(work), companion)
        else:
            prove(data, Path(work), companion)
