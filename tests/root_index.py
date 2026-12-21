"""Opt-in #214 check of one root_nodes growth and the archived reader. See docs/root-index.md."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from prefix_frames import HERE, ROOT, manifest, sources
from branch_walks import check_examples
from decimal_initializer import reject, require
from wasm_immediates import sleb
from trusted import capture, kernel, layout, modulecheck, resize, syntax, wasm
from trusted.contracts import unique_keys
from trusted.specializations import checked_json


def selected_path(ir, file, data):
    n, ts = ir["nodes"], ir["tokens"]
    source = syntax.Source(data)
    parser = syntax.Parser(source, source.locate(ts[n[64921]["token"]]) - 1)
    name, args, results = parser.signature()
    assert name[1] == "check_root_index" and not results
    assert [(v[1], ty) for v, ty in args] == [("c", "Checker&"), ("value", "i64"), ("root", "i64")]
    start = parser.i
    for word in """{ if value >= 0 { if c . root_nodes . len <= value {
        c . root_nodes . resize ( value + 1 , - 1 ) ; }
        c . root_nodes [ value ] = root as i32 ; }""".split():
        parser.take(word)
    for i, pos in [(64932, 3), (64938, 12), (64941, 17), (64948, 19), (64945, 22), (64947, 25),
                   (64946, 26), (64951, 32), (64953, 33), (64957, 36), (64954, 37), (64956, 38)]:
        token = ts[n[i]["token"]]
        assert token["source"] == file and source.locate(token) == start + pos

    # Follow the checked branch through the receiver, signed fill and final cast.
    block = n[n[64921]["right"]]
    branch = n[n[block["first"]]["first"]]
    assert (branch["left"], branch["right"], n[64933]["first"]) == (64932, 64933, 64949)
    assert (n[64949]["left"], n[64949]["next"], n[n[64949]["right"]]["first"]) == (64938, 64957, 64948)
    for i, op, left, right in [(64932, 42, 64930, 64931), (64938, 41, 64936, 64937), (64945, 21, 64943, 64944)]:
        expr = n[i]
        assert (expr["kind"], expr["integer"], expr["left"], expr["right"], expr["aux"]) == (19, op, left, right, 5)
    assert n[64931]["integer"] == 0 and n[64936]["first"] == 64935 and n[64944]["integer"] == 1
    call = n[64948]
    assert (call["kind"], call["type_id"], call["symbol"]) == (20, 0, 18562)
    assert [x["id"] for x in capture.chain(n, call["first"])] == [64941, 64945, 64947]
    for i in (64935, 64941, 64951):
        assert (n[i]["symbol"], n[i]["type_id"]) == (57961, 374)
        receiver = n[n[i]["left"]]
        assert n[receiver["left"]]["symbol"] == n[64922]["symbol"]
    assert all(n[i]["symbol"] == n[64925]["symbol"] for i in (64930, 64937, 64943, 64952))
    assert capture.Projection(ir).term(64947, set()) == "G.Boundary{True{}, 0n}"
    assert (n[64957]["left"], n[64957]["right"], n[64953]["left"], n[64953]["right"]) == (
        64953, 64956, 64951, 64952)
    assert n[64956]["type_id"] == 4 and n[64956]["left"] == 64954 and n[64954]["symbol"] == n[64927]["symbol"]


def reader_layout(ir, projected):
    fields = [57957, 57961, 57965]
    assert projected["bytes"] == 2568 and projected["fields"][10:13] == fields
    assert projected["frame_offsets"][10:13] == [140, 164, 188] and projected["sizes"][10:13] == [24] * 3
    assert [(c["name"], c["offset"], c["table"]["stride"]) for c in projected["observed"]] == [
        ("root_nodes", 164, 4), ("root_symbols", 188, 4)]
    nodes, types = ir["nodes"], ir["types"]
    assert [types[nodes[i]["type_id"]]["element"] for i in fields] == [177, 4, 4]
    assert types[177]["size"] == 16 and types[4]["size"] == 4 and types[4]["flags"] == 0
    members = capture.chain(nodes, types[177]["first"])
    assert [(ir["tokens"][x["token"]]["text"], x["type_id"], x["integer"]) for x in members] == [
        ("value", 4, 0), ("root", 4, 4), ("kind", 4, 8), ("next", 4, 12)]


def changed(raw, machine, i, op, prior, after):
    # Decode boundaries with the existing growth decoder. Re-encode only
    # this instruction and check the whole decoded body on a fresh copy.
    def encode(value):
        if op == "I64":
            return b"\x42" + sleb(value)
        assert op == "Get" and 0 <= value < 128
        return bytes([0x20, value])

    start, end = machine.offsets[i:i + 2]
    assert machine.code[i] == (op, prior) and raw[start:end] == encode(prior)
    new = encode(after)
    assert prior != after and len(new) == end - start
    result = raw[:start] + new + raw[end:]
    actual = resize.Machine(layout.layout(result), 490, b"\x7f\x7e\x7e")
    assert actual.code == machine.code[:i] + [(op, after)] + machine.code[i + 1:]
    return result


def run(raw):
    result = json.loads(subprocess.check_output(["node", HERE / "root_index.mjs"], input=raw))
    assert result["keys"] == [0, 1, 2, 3, 4, 5, -1, -2]
    assert result["symbols"] == [2] and result["nodes"][:2] == [0, 1]
    assert result["heads"] == result["nodes"] + [-1] * (6 - len(result["nodes"])) + [2, -1]
    return result


def publication(result):
    nodes = result["nodes"]
    require(len(nodes) == 5, "length")
    require(nodes[4] == 3, "slot")
    require(nodes[2:4] == [-1, -1], "fill")


def reader_examples(folder, hashes, result):
    def rows(xs):
        return "[" + ",".join("[Z.mask(32n)]" if x == -1 else f"[{x}n]" for x in xs) + "]"

    values = rows(result["nodes"]) + "," + rows(result["symbols"]) + ","
    cases = []
    for key, answer in zip(result["keys"], result["heads"], strict=True):
        array = result["nodes"] if key >= 0 else result["symbols"]
        index = key if key >= 0 else ~key
        arg = f"{key}n" if key >= 0 else f"Nat.sub(Z.mask(64n),{index}n)"
        # A stored i32 -1 widens to a Word. Missing keys take the literal exit.
        expected = (f"S.Good{{S.Word{{{answer % 2**64}n}}}}" if index < len(array)
                    else "S.Good{S.Limit{True{}, 0n}}")
        cases.append((values + arg, True, expected))
    with tempfile.TemporaryDirectory() as temp:
        for stem in ("Semantics", "Goose", "Signed", "Bits", "Capture", "Requires", "Contracts"):
            name = stem + ".bend"
            raw = (folder / name).read_bytes()
            modulecheck.same(kernel.digest(raw), hashes[name], name)
            (Path(temp) / name).write_bytes(raw)
        check_examples(Path(temp), cases)


def reader_identity(archive, record):
    require(record.get("function") == "check_root_head" and record.get("params") is None and
            record.get("module") == str(Path(archive["tree"]) / "checker.goose"), "reader member")
    for key in ("source", "sources_sha256", "ir_sha256", "flags", "goosew", "extractor_sha256", "bend", "bendtt"):
        require(record[key] == archive[key], "reader " + key)
    require(record["artifacts_sha256"]["Module.wasm"] == archive["wasm_sha256"], "reader Wasm")
    require(record["wasm"]["function_index"] == 489, "reader index")


def reader_receipt(module, archive, receipt, expected):
    members = [m for m in archive["functions"] if m["root"] == 64866]
    if receipt is None:
        require(len(members) == 1, "missing check_root_head, supply --reader-receipt and --expect-reader")
        receipt = modulecheck.member(module.parent, 64866)
        expected = members[0]["receipt_sha256"]
    else:
        require(not members, "use the archived check_root_head member")
    content = receipt.read_bytes()
    modulecheck.same(kernel.digest(content), expected, "reader receipt")
    record = json.loads(content, object_pairs_hook=unique_keys)
    reader_identity(archive, record)
    for name, sha in record["artifacts_sha256"].items():
        require(Path(name).name == name and name not in ("", ".", ".."), "reader artifact name")
        modulecheck.same(kernel.digest((receipt.parent / name).read_bytes()), sha, name)
    print("Verified reader receipt", expected)
    return receipt, record, content


def check(module, checkout, expected, receipt, expected_reader):
    archive, original = manifest(module, expected)
    receipt, record, content = reader_receipt(module, archive, receipt, expected_reader)
    # Keep the role and cross-build checks independent of the input digests.
    reject("reader member", reader_identity, archive, archive)
    for key in ("goosew", "sources_sha256", "flags", "ir_sha256"):
        reject("reader " + key, reader_identity, archive, {**record, key: None})
    reject("reader Wasm", reader_identity, archive, {**record, "artifacts_sha256": {"Module.wasm": "other"}})
    reject("reader index", reader_identity, archive, {**record, "wasm": {"function_index": 490}})
    files = sources(archive, checkout)
    base = module.parent
    raw = (base / "Module.wasm").read_bytes()
    assert kernel.digest(raw) == archive["wasm_sha256"]
    ir = checked_json(base / "Checked.json", archive["ir_sha256"])
    stats = checked_json(base / "Stats.json", archive["stats_sha256"])
    assert ir["sources"] == list(archive["sources_sha256"]) and ir["pointer_bytes"] == 4
    binary = layout.layout(raw)
    indices = layout.checked_indices(ir, binary, stats)
    file = ir["sources"].index(str(Path(archive["tree"]) / "checker.goose"))
    select = capture.Selector(ir)
    for name, root, index in [("check_root_index", 64921, 490), ("check_root_head", 64866, 489)]:
        assert select.select(name, None, file)["id"] == root and indices[root] == index
    selected_path(ir, file, files[file])
    # Bind even a separately retained receipt to this archive's full IR and
    # module. Do not add a member to either inventory or rewrite a receipt.
    folder = receipt.parent
    projected = select.capture("check_root_head", None, file)
    assert projected.evidence["root"] == 64866 and list(record["sources_sha256"]) == ir["sources"]
    assert (folder / "CheckedRows.json").read_text() == projected.rows_json()
    assert json.loads((folder / "capture.json").read_bytes()) == json.loads(json.dumps(projected.evidence))
    assert (folder / "Capture.bend").read_bytes() == projected.modules()["Capture.bend"].encode()
    assert (folder / "Module.wasm").read_bytes() == raw
    target = wasm.decode(ir, projected, Path(ir["sources"][file]), indices, binary).metadata
    assert record["wasm"] == {**target, "optimization": archive["optimization"], "flags": archive["flags"][:2]}
    reader_layout(ir, record["signature"]["projected"])
    subprocess.run([ROOT / "gooxedo", "replay", receipt, "--kernel-only", "--require-current"], check=True)

    # Instruction decoding only. The standalone resize projection does not
    # cover this three-argument Checker method.
    writer = resize.Machine(binary, 490, b"\x7f\x7e\x7e")
    assert writer.info["body_sha256"] == "c2b0bb1f2562406c5066beca8116093e758d107886d1d5873b797e587112a7f3"
    good = run(raw)
    publication(good)
    reader_examples(receipt.parent, record["artifacts_sha256"], good)
    for label, i, op, old, new, expected_nodes in [
        ("fill", 55, "I64", -1, -2, [0, 1, -2, -2, 3]),
        ("length", 45, "I64", 1, 2, [0, 1, -1, -1, 3, -1]),
        ("slot", 264, "Get", 1, 2, [0, 1, -1, 3, -1]),
    ]:
        observed = run(changed(raw, writer, i, op, old, new))
        assert observed["nodes"] == expected_nodes
        reject(label, publication, observed)
    assert module.read_bytes() == original and receipt.read_bytes() == content
    print("Node observed", good["nodes"], "and the publication checks rejected changed fill, length and slot")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("module", type=Path)
    p.add_argument("--checkout", required=True, type=Path)
    p.add_argument("--expect-manifest", required=True)
    p.add_argument("--reader-receipt", type=Path, help="separate check_root_head receipt.json with its artifacts")
    p.add_argument("--expect-reader", help="independently recorded SHA-256 of the separate receipt.json")
    args = p.parse_args()
    if (args.reader_receipt is None) != (args.expect_reader is None):
        p.error("supply --reader-receipt and --expect-reader together")
    check(args.module.resolve(), args.checkout, args.expect_manifest, args.reader_receipt, args.expect_reader)
