"""Opt-in #229 guard check. Reuse the default -O2 archive and pinned checkout.

python3 tests/expansion_binding.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
    --expect-manifest "$MANIFEST_SHA256"

The test supplies the inlined helper's i32 result to the extracted guard.
BendTT checks the two operands and separate arithmetic laws. The full
guard runs in Node only. No capture of the comparison or resolver receipt.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from prefix_frames import HERE, ROOT, manifest, sources
from decimal_initializer import reject, require
from trusted import bend, capture, kernel, layout, modulecheck, reference, syntax, wasm
from trusted.specializations import checked_json


def comparison(ir, files):
    nodes, tokens = ir["nodes"], ir["tokens"]
    selected = [21948, 21949, 21952, 21954, 74723, 74724, 74727, 74730, *range(74743, 74750), 74799]
    rows = [nodes[i] for i in selected]
    checked = syntax.Checked(dict(nodes=rows, functions=[], symbols={}),
                             dict(tokens=[tokens[n["token"]] for n in rows], symbols=[], types=[]), files)
    parser = checked.parser(nodes[21948])
    name, params, result = parser.signature()
    require(name[1] == "node_expansion_binding" and [t for _, t in params] == ["const Program&", "i64"]
            and result == ("i32",) and nodes[21948]["left"] == 21954
            and checked.at(nodes[21954])[1] == "i32" and nodes[21954]["type_id"] == 4, "binding ABI")
    parser = checked.parser(nodes[74723])
    name, params, result = parser.signature()
    require(name[1] == "check_resolve_type" and result == ("i64",) and
            [t for _, t in params] == ["Program&", "Checker&", "i64"], "resolver ABI")
    parser.take("{")
    require(parser.expression()[0] == "if" and nodes[74723]["right"] == 74733
            and nodes[74733]["first"] == 74742 and nodes[74742]["next"] == 74799
            and nodes[74799]["kind"] == 27 and nodes[74799]["left"] == 74749
            and parser.take("if") == checked.at(nodes[74799]), "guard order")
    parsed = parser.binary(1, restricted=True)
    parser.take("{")
    for (label, _), i in zip(params, (74724, 74727, 74730), strict=True):
        arg = nodes[i]
        symbol = ir["symbols"][arg["symbol"]]
        require(label == checked.at(arg) and (symbol["node"], symbol["owner"]) == (i, 74723), "parameter")
        checked.bindings[label[1]] = arg["symbol"]
    require(checked.shape(74749) == parsed, "guard syntax")
    eq, call, neg, mag = (nodes[i] for i in (74749, 74746, 74748, 74747))
    require((eq["kind"], eq["integer"], eq["type_id"], eq["left"], eq["right"]) ==
            (19, 37, 1, 74746, 74748) and parsed[1][1] == "=="
            and tokens[eq["token"]]["kind"] == 37 and eq["symbol"] == -1, "equality")
    require((call["kind"], call["symbol"], call["left"], call["first"]) == (20, 562, 74743, 74744)
            and nodes[74743]["symbol"] == nodes[21948]["symbol"] == 562
            and ir["symbols"][562]["node"] == 21948 and nodes[74744]["next"] == 74745
            and nodes[74745]["next"] == -1 and nodes[74744]["symbol"] == nodes[74724]["symbol"]
            and nodes[74745]["symbol"] == nodes[74730]["symbol"], "call target")
    require(eq["aux"] == call["type_id"] == 4 and neg["type_id"] == mag["type_id"] == 5
            and all(x["coerced_type"] == x["captures"] == -1 for x in (eq, call, neg, mag)), "operand types")
    for i, width in ((eq["aux"], 32), (neg["type_id"], 64)):
        ty = ir["types"][i]
        require((ty["kind"], ty["count"], ty["size"], ty["flags"]) ==
                (3, width, width // 8, 0), "signed width")
    require((neg["kind"], neg["left"], mag["kind"], mag["integer"]) == (18, 74747, 12, 3)
            and parsed[3][1][1] == "-" and parsed[3][2][1][1] == "3", "signed literal")
    projection = capture.Projection(ir)
    projection.record(eq)
    projection.record(call)
    return projection.term(eq["right"], set())


def controls(ir, files, data):
    for i, fields, reason in [(74749, {"aux": 5}, "operand types"), (74747, {"integer": 4}, "guard syntax"),
                              (74746, {"coerced_type": 5}, "operand types")]:
        changed = ir["nodes"].copy()
        changed[i] = {**changed[i], **fields}
        reject(reason, comparison, {**ir, "nodes": changed}, files)

    types = ir["types"].copy()
    types[4] = {**types[4], "flags": 1}
    reject("signed width", comparison, {**ir, "types": types}, files)

    # Keep the number, token and source consistent so the changed
    # sentinel reaches the literal check after the syntax check.
    nodes, tokens = ir["nodes"].copy(), ir["tokens"].copy()
    n = nodes[74747]
    i = n["token"]
    t = tokens[i]
    module = t["source"]
    src = files[module]
    pos = src.tokens[src.locate(t)][0]
    changed = data[module][:pos] + b"4" + data[module][pos + 1:]
    nodes[74747] = {**n, "integer": 4}
    tokens[i] = {**t, "text": "4"}
    reject("signed literal", comparison, {**ir, "nodes": nodes, "tokens": tokens},
           {**files, module: syntax.Source(changed)})
    print("Rejected changed width, coercion, signedness, stale magnitude and consistent -4")


def quote(code, binary):
    reader = layout.Reader(code)
    result = wasm.sequence(reader, lambda i: len(binary.body(i)[1][0]), entry=False)
    reader.done()
    return result


def binding(binary):
    body, sig, meta = binary.body(534)
    helper, helper_sig, helper_meta = binary.body(162)
    require(sig == (b"\x7f\x7f\x7e", b"\x7e") and helper_sig == (b"\x7f\x7e", b"\x7f")
            and meta["local_groups"] == [[16, "i64"], [40, "i32"]]
            and helper_meta["local_groups"] == [[2, "i32"], [1, "i64"]], "Wasm ABI")
    code = body.data
    require(kernel.digest(code) == "c97191ac8426f327e4c324da5fc27ce05a4332481c2a768de40b9fdc3ae25fc5",
            "optimized resolver")
    # Undo only the inliner's two explicit global restores. Both exits
    # assign local 19. Compare the decoded helper after local renaming.
    require(code[191:209].hex() == "02402000212d2002210c2303212e230b212f" and
            code[337:345] == code[378:386] == bytes.fromhex("202e2403202f240b"), "inline boundaries")
    inline = code[209:337] + code[345:378] + code[386:391] + b"\x0b"
    original = quote(helper.data[helper.i:], binary)
    slots = [45, 12, 19, 48, 13]
    renamed = re.sub(r"(W\.(?:Get|Tee|Set)\{)(\d+)n\}", lambda m: m[1] + str(slots[int(m[2])]) + "n}", original)
    require(quote(inline, binary) == renamed, "inline helper")
    guard = code[389:398]
    require(guard == bytes.fromhex("2013427da746450d00"), "guard bytes")
    return guard, meta["body_offset"] + 389


def proof(work, binary, term, guard):
    for name in ("Bits", "CodeSplit", "Encode", "Goose", "Semantics", "Signed", "Wasm"):
        shutil.copyfile(ROOT / "src" / (name + ".bend"), work / (name + ".bend"))
    shutil.copyfile(HERE / "ExpansionBinding.bend", work / "ExpansionBinding.bend")
    env = dict(os.environ)
    command = bend.command("bend", work, env)

    def target(code):
        (work / "Target.bend").write_text(f"""import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Encode.bend as E

def literal() -> G.Expr:
  {term}

def code() -> W.Code:
  {quote(code + bytes([11]), binary)}

def encoded() -> {{E.emit(code(),[]) == {wasm.byte_list(code)} : List<&2,Nat>}}:
  {{==}}
""")

    target(guard)
    subprocess.run([*command, "ExpansionBinding.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    terms = reference.declarations((work / "Proof.bendtt").read_text())
    require({"Target_3a_encoded", "literal", "negative", "operand", "round__trip", "equality"} <= terms.keys(),
            "missing guard theorem")
    kernel.kernel_check(work)
    # Re-encode the new literal too. The second i64 literal is the zero
    # extension of 0xfffffffd. Wrapping alone cannot distinguish it.
    for immediate in (b"\x7c", bytes.fromhex("fdffffff0f")):
        target(guard[:3] + immediate + guard[4:])
        result = subprocess.run([*command, "ExpansionBinding.bend", "--check-only"], cwd=work, env=env,
                                text=True, capture_output=True)
        require(result.returncode == 1 and "Location: operand" in result.stdout + result.stderr,
                f"expected operand rejection for {immediate.hex()} {result}")
    print("BendTT checked the guard encoding, operands and signed bit laws. Bend rejected both changed operands.")


def check(path, checkout, expected):
    archive, original = manifest(path, expected)
    data = sources(archive, checkout)
    raw = (path.parent / "Module.wasm").read_bytes()
    modulecheck.same(kernel.digest(raw), archive["wasm_sha256"], "Module.wasm")
    ir = checked_json(path.parent / "Checked.json", archive["ir_sha256"])
    stats = checked_json(path.parent / "Stats.json", archive["stats_sha256"])
    require(ir["sources"] == list(archive["sources_sha256"]) and ir["pointer_bytes"] == 4, "source order")
    binary = layout.layout(raw)
    indices = layout.checked_indices(ir, binary, stats)
    files = {}
    for name, module, root, index in (("check_resolve_type", "checker.goose", 74723, 534),
                                      ("node_expansion_binding", "model.goose", 21948, 162)):
        i = ir["sources"].index(str(Path(archive["tree"]) / module))
        require(capture.Selector(ir).select(name, None, i)["id"] == root and indices[root] == index, name)
        files[i] = syntax.Source(data[i])
    term = comparison(ir, files)
    controls(ir, files, data)
    guard, offset = binding(binary)
    subprocess.run(["node", HERE / "expansion_binding.mjs", str(offset)], input=raw, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        proof(Path(tmp), binary, term, guard)
    modulecheck.same(path.read_bytes(), original, "unchanged module.json")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--expect-manifest", required=True)
    args = parser.parse_args()
    check(args.module, args.checkout, args.expect_manifest)
