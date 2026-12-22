"""Opt-in #308. Bind short life_set_live spans, never issue a function receipt."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from prefix_frames import HERE, ROOT, manifest, sources
from decimal_initializer import reject
from trusted import capture, kernel, layout, reference, wasm
from trusted.specializations import checked_json

ROOT_ID, INDEX = 243422, 1161
HOSTED = "573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7"
BODY = "967931af82e1ed3b07890f4b5fe21485ba54b6ea89d2f161833630a9473011b7"
RESOLVER = "559adee83d43705d672b8dfd71a99cbb10b75bd4a0df5aa5ebefe36464573e6e"
SPANS = (("borrow", 297, 374, 3), ("flag", 376, 399, 3),
         ("mark", 3390, 3497, 5), ("clear", 6408, 6518, 5),
         ("erase", 6212, 6317, 5), ("retest", 6319, 6408, 4),
         ("guarded", 6317, 6519, 9))
OPERANDS = (("wordindex", 1417, 1424, 0), ("masks", 2888, 2911, 0),
            ("datahead", 6319, 6366, 3), ("guardtail", 6366, 6408, 1),
            ("summaryhead", 6408, 6455, 3), ("prestore", 6455, 6515, 2))


def expressions(ir, src, lines):
    # Check the original links directly. The scalar operands can use term()
    # even though neither a void borrow nor the indexed store can be captured.
    nodes, types = ir["nodes"], ir["types"]
    fn = capture.Selector(ir).select("life_set_live", None, src)
    assert fn["id"] == ROOT_ID
    p, scope = capture.Projection(ir), set()
    params = list(capture.chain(nodes, fn["first"]))
    owner = params[0]
    assert [v["type_id"] for v in params] == [930, 5, 1]
    rec = p.record_reference(owner["type_id"])
    assert rec["name"] == "Lifetimes&" and rec["bytes"] == 5048
    for j, arg in enumerate(params):
        assert p.bind(fn, arg, 4, scope, rec if j == 0 else None) == j

    def at(n, line, text):
        t = p.record(n)
        assert (t["source"], t["line"], t["text"]) == (src, line, text)
        start = t["column"] - 1
        assert lines[line - 1][start:start+len(text)] == text.encode()

    def table(index, ordinal, name, off, line):
        assert index["kind"] == 22 and index["third"] == -1
        member = nodes[index["left"]]
        at(member, line, name)
        assert member["kind"] == 21 and member["symbol"] == rec["fields"][ordinal]
        assert rec["frame_offsets"][ordinal] == off
        assert nodes[member["symbol"]]["type_id"] == member["type_id"]
        base = nodes[member["left"]]
        assert (base["kind"], base["integer"], base["type_id"]) == (18, 23, rec["element"])
        assert nodes[base["left"]]["symbol"] == owner["symbol"]
        shape = p.table_layout(member["type_id"])
        assert shape["mode"] == "inline" and shape["row"] == index["type_id"]
        return shape

    decl = nodes[243459]
    at(decl, 2502, "ck")
    symbol = ir["symbols"][decl["symbol"]]
    assert (symbol["owner"], symbol["node"], symbol["type_id"]) == (ROOT_ID, decl["id"], decl["type_id"])
    ref, borrow = types[decl["type_id"]], nodes[decl["right"]]
    assert (ref["kind"], ref["flags"], ref["size"], ref["element"]) == (7, 4, 4, 120)
    assert (borrow["kind"], borrow["integer"], borrow["type_id"]) == (18, 49, decl["type_id"])
    row = nodes[borrow["left"]]
    keys = table(row, 60, "cell_keys", 1320, 2502)
    assert keys["row"] == 120 and keys["stride"] == 21 and p.row_key(row, scope) == "G.Name{1n}"
    for use, line in ((243467, 2503), (243718, 2528), (243837, 2545)):
        field = nodes[use]
        at(field, line, "global")
        assert field["kind"] == 21 and p.observe_column(field, keys) == 5
        base = nodes[field["left"]]
        assert (base["kind"], base["integer"], base["type_id"]) == (18, 23, 120)
        name = nodes[base["left"]]
        at(name, line, "ck")
        assert (name["kind"], name["type_id"], name["symbol"]) == (17, ref["id"], decl["symbol"])
    assert keys["columns"] == [dict(ordinal=5, offset=20, type=1, name="global")]
    # One fresh term per read on the supplied current record. No snapshot.
    col = f"G.Column{{G.Member{{0n,60n}},G.Pair{{{p.row_key(row, scope)},G.Integer{{5n}}}}}}"
    result = "\n\ndef key() -> G.Expr:\n  " + p.column_value(1, col) + "\n"
    bindings = []
    for node in (243589, 243646, 243659):  # word, one, group_bit
        decl = nodes[node]
        init = p.term(decl["right"], scope)
        bindings.append((p.bind(fn, decl, 10, scope), init))

    def let(label, expr, values):
        for slot, init in reversed(values):
            expr = f"G.Let{{{slot}n,{init},{expr}}}"
        return f"\ndef {label}() -> G.Expr:\n  {expr}\n"

    bit = nodes[243651]
    at(bit, 2522, "bit")
    assert nodes[243646]["next"] == bit["id"] and bit["next"] == 243659
    init = p.term(bit["right"], scope)
    data = bindings[:2] + [(p.bind(fn, bit, 10, scope), init)]
    for node, line, tag, op, label in ((243716, 2527, 32, "S.BitOr{64n}", "setword"),
                                      (243834, 2544, 31, "S.AndNot64{}", "clearword"),
                                      (243818, 2543, 31, "S.AndNot64{}", "erasebit")):
        action = nodes[node]
        at(action, line, "|=" if tag == 32 else "&=")
        assert (action["kind"], action["integer"], action["symbol"]) == (36, tag, -1)
        entry = nodes[action["left"]]
        summary = node != 243818
        ordinal, name, offset = ((89, "live_holder_words", 1856) if summary
                                 else (88, "live_holder_bits", 1832))
        words = table(entry, ordinal, name, offset, line)
        assert (words["stride"], words["row"]) == (8, 9)
        index = p.row_key(entry, scope)
        operand = nodes[action["right"]]
        if tag == 31:
            # The same checked operand form as the scalar x & ~y rule.
            at(operand, line, "~")
            assert (operand["kind"], operand["type_id"], operand["integer"]) == (18, 9, 48)
            assert all(operand[key] == -1 for key in ("symbol", "coerced_type", "first", "aux",
                                                       "right", "third", "captures"))
            operand = nodes[operand["left"]]
        assert operand["type_id"] == 9
        value = p.term(operand["id"], scope)
        assert value == ("G.Name{5n}" if summary else "G.Name{6n}")
        old = f"G.Column{{G.Member{{0n,{ordinal}n}},G.Pair{{{index},G.Integer{{0n}}}}}}"
        result += let(label, f"G.Binary{{{op},{old},{value}}}", bindings if summary else data)

    # The test following &= reads the same field and index from the post-state.
    branch = nodes[nodes[243818]["next"]]
    at(branch, 2544, "if")
    assert (branch["kind"], branch["id"], branch["third"]) == (27, 243835, -1)
    body = nodes[branch["right"]]
    assert (body["kind"], body["first"], nodes[243834]["next"]) == (11, 243834, -1)
    test = nodes[branch["left"]]
    at(test, 2544, "==")
    assert (test["kind"], test["type_id"], test["aux"], test["integer"],
            test["symbol"]) == (19, 1, 9, 37, -1)
    entry, zero = nodes[test["left"]], nodes[test["right"]]
    assert table(entry, 88, "live_holder_bits", 1832, 2544)["row"] == 9
    index = p.row_key(entry, scope)
    assert index == p.row_key(nodes[nodes[243818]["left"]], scope) == "G.Name{3n}"
    at(zero, 2544, "0")
    assert (zero["kind"], zero["type_id"], zero["integer"]) == (12, 9, 0)
    read = f"G.Column{{G.Member{{0n,88n}},G.Pair{{{index},G.Integer{{0n}}}}}}"
    result += let("isempty", f"G.Binary{{S.Eq{{}},{read},{p.term(zero['id'], scope)}}}", bindings[:1])
    return result


def windows(raw, operands=False):
    binary = layout.layout(raw)
    reader, sig, _ = binary.body(INDEX)
    assert sig == (b"\x7f\x7e\x7f", b"")
    code = reader.data[reader.i:]
    assert len(code) == 6860 and kernel.digest(code) == BODY
    # Syntactic check only. No call outside the selected windows gets
    # execution credit. Local 4 survives, its referent still needs framing.
    whole = wasm.sequence(reader, lambda _: None)
    reader.done()
    assert whole.count("W.Set{4n}") == 1
    tail = whole.split("W.Set{4n}")[1]
    assert "W.Tee{4n}" not in tail and "W.Ones64{4n}" not in tail
    if operands:
        # Conservative byte test for local.set / local.tee, including
        # the first seven bits of a padded local index. No gap execution.
        for local, start in ((12, 1424), (13, 2901), (14, 2911)):
            assert code[start-2:start] == bytes([0x21, local])
            assert not any(code[i] in (0x21, 0x22) and code[i+1] & 127 == local
                           for i in range(start, 6515))
        assert code[6515:6518] == b"\x37\x03\x00"
    # Only the inline header path is claimed. The alternate header helper
    # stays a DeadCall and the bounds-failure handler stays an Abort.
    resolver, sig, child = binary.body(3069)
    assert sig == (b"\x7f\x7f", b"\x7f")
    body = wasm.Body.read(resolver, None, [])
    assert kernel.digest(body.instructions) == RESOLVER
    text = """import Base
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Encode.bend as E

""" + body.declaration(3069)
    for name, lo, hi, count in SPANS + (OPERANDS if operands else ()):
        calls = []

        def link(index):
            if index == 3071:
                return None
            assert index == 3069
            calls.append("E.Link{W.Groups{125n,23n},2n,callee3069()}")
            return 2

        span = code[lo:hi]
        # End delimits the decoder input only. E.emit certifies exactly [lo,hi).
        window = wasm.Body.read(layout.Reader(span + b"\x0b"), link, [])
        assert len(calls) == count
        text += f"""

def {name}() -> W.Code:
  {window.code}

def {name}bytes() ->
  {{E.emit({name}(),Nil{{}}) == {wasm.byte_list(span)} : List<&2,Nat>}}:
  {{==}}

def {name}links() ->
  {{E.calls({name}()) == [{','.join(calls)}] : List<&2,E.Binding>}}:
  {{==}}
"""
    assert code[3497:3522] == b"\x02\x40" + code[376:399]
    assert code[6317:6319] == b"\x02\x40" and code[6402:6408] == b"\x42\x00\x51\x45\x0d\x00"
    assert code[6518:6544] == b"\x0b\x02\x40" + code[376:399]
    return text, code, child


def audit(defs, code, operands=False):
    # Check both statements against the actual spans. All three
    # occurrences of the reload must equal the same checked quote.
    index = kernel.constructor("Wasm_3a_Groups", kernel.nat(125), kernel.nat(23))
    link = kernel.constructor("Encode_3a_Link", index, kernel.nat(2), "Target_3a_callee3069")
    spans = (*SPANS, ("flag", 3499, 3522, 3), ("flag", 6521, 6544, 3))
    for name, lo, hi, count in spans + (OPERANDS if operands else ()):
        label = "Target_3a_" + name
        wire = kernel.vector(map(kernel.nat, code[lo:hi]))
        wire_type = f"{{(Encode_3a_emit {label} (.Nil, ())) == {wire} : (List -.Q2 -Nat)}}"
        if not defs[label + "bytes"].startswith(f"{label}bytes : {wire_type} =\n"):
            raise ValueError("changed " + name + " bytes")
        links = kernel.vector([link] * count)
        link_type = f"{{(Encode_3a_calls {label}) == {links} : (List -.Q2 -Encode_3a_Binding)}}"
        assert defs[label + "links"].startswith(f"{label}links : {link_type} =\n")


def paired_wire(defs, code):
    # Bind the model's opcode to the same store as the certified clear span.
    wire = kernel.vector(map(kernel.nat, code[6515:6518]))
    statement = ("Paired_3a_wire : {(Encode_3a_emit Paired_3a_opcode (.Nil, ())) == "
                 + wire + " : (List -.Q2 -Nat)} =\n")
    if not defs["Paired_3a_wire"].startswith(statement):
        raise ValueError("changed paired store bytes")


def prove(modules, work, terms, operands=False, paired=False):
    operands = operands or paired
    target, code, _ = windows(modules[0], operands)
    for stem in (*reference.LIBRARIES["source"], *reference.LIBRARIES["wasm"],
                 *reference.LIBRARIES["store"], "SelectedFlow"):
        shutil.copyfile(ROOT / "src" / (stem + ".bend"), work / (stem + ".bend"))
    (work / "Target.bend").write_text(target + terms)
    shutil.copyfile(HERE / "LifeKeyFrame.bend", work / "LifeKeyFrame.bend")
    imports = "import Base\nimport ./LifeKeyFrame.bend as F\n"
    if operands:
        shutil.copyfile(HERE / "LifeStore.bend", work / "LifeStore.bend")
        imports += "import ./LifeStore.bend as L\n"
    if paired:
        shutil.copyfile(HERE / "Paired.bend", work / "Paired.bend")
        imports += "import ./Paired.bend as P\n"
    (work / "Verify.bend").write_text(imports)
    subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], cwd=work, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    defs = reference.declarations(book)
    for raw in modules:
        quoted, instructions, child = windows(raw, operands)
        assert (quoted, instructions) == (target, code)
        kernel.audit_encoding(book, raw, child, 3069)
        audit(defs, instructions, operands)
        if paired:
            paired_wire(defs, instructions)
            reject("changed paired store bytes", paired_wire, defs,
                   instructions[:6515] + b"\x36\x02\x00" + instructions[6518:])
            subprocess.run(["node", HERE / "life_key_pair.mjs"], input=instructions, check=True)
    for name in ("address", "past", "setaddress", "clearaddress", "prior", "marked", "cleared",
                 "setmatch", "clearmatch", "apart", "physical", "snapshot", "overlap", "stale",
                 "staleset", "staleclear", "otherbit", "lastbit", "sourceother", "sourcelast",
                 "remaining", "empty", "skip", "fallthrough", "stillbound", "survivor",
                 "readback", "bothwords", "framed", "retained", "staleguard", "earlyclear"):
        assert "LifeKeyFrame_3a_" + name in defs
    # Change local operands independently of the module digest.
    for name, pos, old in (("flag", 3500, 4), ("flag", 6522, 4),
                           ("mark", 3481, 14), ("clear", 6499, 14),
                           ("erase", 6298, 13), ("retest", 6388, 12)):
        assert code[pos-1:pos+1] == bytes([0x20, old])
        new = 13 if name == "retest" else old - 1
        reject("changed " + name + " bytes", audit, defs, code[:pos] + bytes([new]) + code[pos+1:])
    # Redirect the data access to the real summary field, then change the guard literal.
    assert code[6220:6223] == b"\x41\xa8\x0e" and code[6416:6419] == b"\x41\xc0\x0e"
    reject("changed erase bytes", audit, defs, code[:6220] + code[6416:6419] + code[6223:])
    reject("changed retest bytes", audit, defs, code[:6403] + b"\x01" + code[6404:])
    if operands:
        for name in ("computed", "stored", "datahead", "retested", "summaryhead", "pending",
                     "unkeyed", "physical", "agrees"):
            assert "LifeStore_3a_" + name in defs
        for name, pos, before, after in (("wordindex", 1420, 6, 5), ("masks", 2906, 63, 62)):
            assert code[pos-1:pos+1] == bytes([0x42, before])
            reject("changed " + name + " bytes", audit, defs, code[:pos] + bytes([after]) + code[pos+1:], True)
        print("Checked six additional spans through byte 6514 and two changed constants")
    if paired:
        for name in ("bound", "paired", "bytes", "source", "borrowed", "reread", "latest", "other",
                     "changed", "stale", "stalegroup", "crossing", "mismatch", "owner", "moved",
                     "wrongaddr", "width", "swapped", "alias", "onkey", "onreceiver", "misaligned",
                     "redirected", "wrongop"):
            assert "Paired_3a_" + name in defs
        print("Test View at byte 6515 with explicit field-89 authority. W.exec stops before this store.")
    print("BendTT", kernel.digest(book.encode()), reference.audit(work, book, target=True, contracts=False))
    print("Checked nine spans in both profiles and eight encoding rejections")


def inputs(module, checkout, hosted, expected):
    archive, original = manifest(module, expected)
    files = sources(archive, checkout)
    folder = module.parent
    ir = checked_json(folder / "Checked.json", archive["ir_sha256"])
    assert kernel.digest((hosted / "Checked.json").read_bytes()) == archive["ir_sha256"]
    assert ir["pointer_bytes"] == 4 and ir["sources"] == list(archive["sources_sha256"])
    src = ir["sources"].index(str(Path(archive["tree"]) / "checker_lifetimes.goose"))
    assert kernel.digest(files[src]) == "1fd2b3b1ca7b12ed6622add04df9b159c55a079aadb8a6cc3fb296c752e1f006"
    terms = expressions(ir, src, files[src].splitlines())
    modules = []
    for directory, digest, stats_hash in (
        (folder, archive["wasm_sha256"], archive["stats_sha256"]),
        (hosted, HOSTED, "0810477d8f212ef46ef0df6b6a9ebe94ef8b99f7b46603fe37e54e51e634219f"),
    ):
        raw = (directory / "Module.wasm").read_bytes()
        assert kernel.digest(raw) == digest
        stats = checked_json(directory / "Stats.json", stats_hash)
        assert layout.checked_indices(ir, layout.layout(raw), stats)[ROOT_ID] == INDEX
        modules.append(raw)
    assert module.read_bytes() == original
    return modules, terms


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--hosted", type=Path, required=True)
    parser.add_argument("--expect-manifest", required=True)
    parser.add_argument("--store-operands", action="store_true",
                        help="Also check the last-bit path up to the pending summary store")
    parser.add_argument("--paired-model", action="store_true",
                        help="Include --store-operands and a separate fixed two-table specification (needs Node)")
    args = parser.parse_args()
    modules, terms = inputs(args.module.resolve(), args.checkout, args.hosted, args.expect_manifest)
    with tempfile.TemporaryDirectory() as temp:
        prove(modules, Path(temp), terms, args.store_operands, args.paired_model)
