"""A byte writer that reads records: accepted shapes, near misses and changed evidence."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(__file__).with_suffix(".goose")
ACCEPTED = ["label", "trailing", "numbered", "staged", "printed"]
SIGNATURE = "fn label(b: Book&, out: u8[>..]&, id: i64) {"
CALL = "    label(b, out, id); staged"
# Each edited copy is a valid program. Both extractors have to refuse it.
REFUSED = [
    ("label", [("    if kind == 1 { text(out", "    b.count = kind;\n    if kind == 1 { text(out")]),
    ("label", [("    if kind == 1 { text(out", "    note(b);\n    if kind == 1 { text(out")]),
    ("label", [("    if kind == 1 { text(out", "    b.items[0].kind = 2;\n    if kind == 1 { text(out")]),
    ("label", [("out.push('?')", "b.notes.push('?')")]),
    ("label", [('text(out, "one")', 'text(b.notes, "one")')]),
    ("label", [(SIGNATURE, SIGNATURE.replace("id: i64", "id: i64, more: u8[>..]&")), (CALL, CALL.replace("id)", "id, other)")),
               ("label(b, out, id); }", "text(out, \"x\"); }"), ("label(b, out, id); out.push('~')", "out.push('~')"),
               ("out.push('?')", "more.push('?')")]),
    ("label", [("kind == 1", "out[id] == 49")]),
    ("label", [("    if kind == 1 { text(out", "    for i in 0..3 { out.push('-'); }\n    if kind == 1 { text(out")]),
    ("numbered", [("    if kind == 1 { text(out", "    b.count = kind;\n    if kind == 1 { text(out")]),
    ("staged", [('out.append("low\\n");', "b.count = 1;")]),
    ("staged", [('out.append("low\\n");', "note(b);")]),
    ("staged", [('out.append("low\\n");', 'b.notes.append("low\\n");')]),
    ("staged", [("if id > 4 { out", "if id > 4 { b.count = 2; out")]),
    ("printed", [('"=", kind_of(b, id)', '"=", out.len')]),
    ("printed", [('"=", kind_of(b, id)', '"=", kind_of(b, out.len)')]),
    ("printed", [('out.format("item "', 'b.notes.format("item "')]),
    ("printed", [('"=", kind_of(b, id)', '"=", id > 0')]),
]
CASES = [
    ("table offset", "200a200441f60210fd1741146a", "200a200441f60210fd1741186a"),
    ("row stride", "41b4016c", "41b5016c"),
    ("aggregate kind", "2009420551", "2009420451"),
    ("second aggregate kind", "2009420851", "2009420751"),
    ("literal address", "42eebf878020", "42efbf878020"),
    ("literal length", "42f0bf878030", "42f0bf878020"),
    ("record as buffer", "2001210342eebf", "2000210342eebf"),
]


def shapes(goosew):
    original = SOURCE.read_text()
    for name, changes in [*((n, None) for n in ACCEPTED), *REFUSED]:
        text = original
        for old, new in changes or []:
            assert text.count(old) == 1, old
            text = text.replace(old, new)
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "writer.goose"
            path.write_text(text)
            ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
            words = {t["id"]: t["text"] for t in ir["tokens"]}
            root, = (n["id"] for n in ir["nodes"] if n["kind"] == 3 and words[n["token"]] == name)
            model = subprocess.run([ROOT / "gooxedo", "model", "--library", path, name], capture_output=True, text=True)
            try:
                capture.capture_root(ir, root)
            except ValueError as error:
                assert changes, (name, str(error))
                assert model.returncode, (name, changes, "accepted by the extractor", str(error))
            else:
                assert not changes, (name, changes, "accepted by the capture")
                assert not model.returncode, model.stderr
    print("Captured", len(ACCEPTED), "writers beside a record and refused", len(REFUSED), "edited copies")


def rejected(call, label):
    try:
        call()
    except ValueError:
        return
    raise AssertionError(f"accepted {label}")


def evidence(folder, record):
    data = json.loads((folder / "capture.json").read_bytes())
    assert kernel.audit_output(data, data["functions"][0]) == 1

    def refuse(label, edit):
        other = copy.deepcopy(data)
        edit(other, other["functions"][0], {t["id"]: t for t in other["components"]})
        rejected(lambda: kernel.audit_output(other, other["functions"][0]), label)

    writer = data["functions"][0]["writer"]
    ref, array = writer["id"], writer["element"]
    program = data["functions"][0]["params"][0]
    name = next(n for n in data["nodes"] if n["kind"] == 17)
    assignment = {**name, "id": -5, "kind": 36, "left": name["id"]}
    # var s = b.notes[..]; s[0] = 1;
    view = [{**name, "id": -6, "kind": 10, "flags": 1, "symbol": -9, "right": name["id"]},
            {**name, "id": -7, "symbol": -9}, {**name, "id": -8, "kind": 22, "left": -7},
            {**assignment, "left": -8}]
    edits = [
        ("record position", lambda d, f, t: f["writer"].update(position=0)),
        ("scalar position", lambda d, f, t: f["writer"].update(position=2)),
        ("missing position", lambda d, f, t: f["writer"].pop("position")),
        ("writer flag", lambda d, f, t: f["writer"].update(fixed=True)),
        ("buffer name", lambda d, f, t: f["writer"].update(name="i32[>..]&")),
        ("buffer type", lambda d, f, t: f["writer"].update(id=program)),
        ("second buffer", lambda d, f, t: f["params"].append(ref)),
        ("result", lambda d, f, t: f["results"].append(5)),
        ("written record", lambda d, f, t: f.update(stores=[0])),
        ("receiver", lambda d, f, t: f.update(receiver=0)),
        ("shared buffer", lambda d, f, t: t[ref].update(flags=1)),
        ("element width", lambda d, f, t: t[array].update(element=5)),
        ("fixed array", lambda d, f, t: t[array].update(array_kind=2)),
        ("void helper", lambda d, f, t: d["functions"][3].pop("writer")),
        ("helper buffer", lambda d, f, t: d["functions"][3]["writer"].update(id=program)),
        ("growing helper", lambda d, f, t: d["functions"][3]["writer"].update(growth=1)),
        ("storing query", lambda d, f, t: d["functions"][1].update(stores=[0])),
        ("mutable query", lambda d, f, t: d["functions"][1].update(reference=program)),
        ("view store", lambda d, f, t: d["nodes"].extend(view)),
        ("dangling store", lambda d, f, t: d["nodes"].append({**assignment, "left": -7})),
        ("record store", lambda d, f, t: d["nodes"].append(assignment)),
    ]
    for label, edit in edits:
        refuse(label, edit)
    print("Rejected", len(edits), "changes to the output evidence")

    # The proof has to start with the buffer at its own address and read the
    # final bytes of that buffer, not of a record.
    proof = (folder / "Proof.bendtt").read_text()
    args = record["signature"], data, record["function"], record["wasm"]
    kernel.audit_inputs(proof, *args)
    start = proof.index("\nTarget_3a_inputs :")
    end = proof.index("\n\n", start + 1)
    inputs = proof[start:end]
    three = "(.Succ, ((.Succ, ((.Succ, ((.Zero, ()), ())), ())), ()))"
    changes = [("(.Wasm_3a_Output, (x3, (x1, (" + three, "(.Wasm_3a_Output, (x3, (x1, ((.Zero, ())"),
               ("(.Wasm_3a_Output, (x3", "(.Wasm_3a_Output, (x4"), ("(.Wasm_3a_Record, (x4", "(.Wasm_3a_Record, (x3"),
               ("(.Wasm_3a_Record, ", "(.Wasm_3a_Mutable, ")]
    for old, new in changes:
        assert inputs.count(old) == 1, old
        rejected(lambda: kernel.audit_inputs(proof[:start] + inputs.replace(old, new) + proof[end:], *args), new)

    def statements(book):
        return kernel.exact_checks(book, record["signature"], record["wasm"], None, None)

    checked = statements(proof)
    one = "+(.Succ, ((.Zero, ()), ()))"
    for name in ("execution", "compiled"):
        expected = f"Target_3a_{name} : {checked[name]} ="
        old = f") {one})), ())))"
        assert proof.count(expected) == 1 and expected.count(old) == 1, name
        rejected(lambda: statements(proof.replace(expected, expected.replace(old, ") +(.Zero, ()))), ())))"))),
                 f"{name} of the record's address")
    print("Rejected", len(changes), "wrong initial states and 2 wrong output addresses")


def source(folder):
    ir, root, _ = checked_rows(folder)
    nodes, types = ir["nodes"], ir["types"]
    book, out, kind = kernel.siblings(nodes[root]["first"], nodes)
    data = json.loads((folder / "capture.json").read_bytes())
    calls = [nodes[n["id"]] for n in data["nodes"] if n["kind"] == 20 and n["type_id"] == 0]
    first = next(n for n in calls if nodes[nodes[n["first"]]["next"]]["kind"] == 14)
    target, literal = nodes[first["first"]], nodes[nodes[first["first"]]["next"]]
    ref = types[out["type_id"]]
    reject_ir(ir, root, [
        (first, "type_id", 5), (first, "first", literal["id"]), (target, "symbol", book["symbol"]),
        (target, "type_id", book["type_id"]), (target, "symbol", kind["symbol"]), (literal, "type_id", 5),
        (out, "type_id", book["type_id"]), (kind, "type_id", out["type_id"]),
        (ref, "flags", 1), (ref, "size", 8), (types[ref["element"]], "array_kind", 2), (types[ref["element"]], "element", 5),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    evidence(folder, record)
    source(folder)
    reject_wasm(folder, record, CASES)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder / "Module.wasm",
                    str(record["wasm"]["function_index"])], check=True)
