"""Check functions that write code, events and labels through one record.

Run without arguments to compile edited sources and to replay compiled
bodies that a wrong plan could misread. With a receipt folder, check its
audit, its compiled bytes and its native behaviour.
"""
import copy
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel
from changes import checked_rows, reject_ir, reject_wasm

SOURCE = Path(__file__).with_suffix(".goose")
FIRST, POP, DEPTH = "    control(f, 11);", "    f.labels.pop();\n", "f.depth = f.depth + 1;"
BRANCH = "if kind == 3 { control(f, 5); }"
SECOND = ("fn target(f: Body&, ", "fn target(f: Body&, other: Body&, ")
ACCEPTED = [
    [],
    [(BRANCH, "if kind == 4 { return; }\n    " + BRANCH)],
    [(POP, "    if kind == 9 { control(f, 1); return; }\n" + POP)],
    # A saved length keeps its value while the buffer grows.
    [(FIRST, "    let n = f.code.len;\n" + FIRST + "\n    f.depth = n;")],
    [(DEPTH, "f.depth = f.code.len;")],
    [(DEPTH, "f.depth = f.labels[0];")],
    [(DEPTH, "f.record_events = false;")],
    [(BRANCH, "if kind == 3 { let n = f.depth; control(f, n); }")],
    # Bytes come first, as in a writer of one byte field.
    [(FIRST, "    byte(f.code, 1);")],
]
# Every copy is a valid program. Both readers have to refuse it.
REFUSED = [
    ([SECOND], "table access in an update"),
    ([SECOND, ("control(f, 11)", "control(other, 11)")], "table access in an update"),
    ([SECOND, ("f.labels.push", "other.labels.push")], "table access in an update"),
    ([SECOND, ("f.labels.pop", "other.labels.pop")], "table access in an update"),
    ([SECOND, ("f.depth = f", "other.depth = f")], "table access in an update"),
    ([(FIRST, "    let g: Body& = f;\n    control(g, 11);")], "expected an immutable i64 name"),
    ([(POP, POP + "    byte(f.spare, 1);\n")], "different output fields"),
    ([("    byte(f.code, opcode);", "    byte(f.spare, opcode);")], "unrelated emission table"),
    ([(POP, "    f.depth = f.labels.pop();\n")], "unsupported builtin call"),
    ([("f.labels.push(kind)", "f.labels.push(f.labels.pop())")], "unsupported builtin call"),
    ([(FIRST, "    var n: i64 = 1;\n    n = n + 1;\n    control(f, n);")], "expected an immutable i64 name"),
    ([(BRANCH, "while f.depth < 3 { control(f, 5); f.depth = f.depth + 1; }")], "expected a direct emission call"),
    # Without any event the record of events is missing.
    ([(FIRST, "    byte(f.code, 1);"), (BRANCH, "if kind == 3 { byte(f.code, 2); }")], "unrelated emission table"),
    ([(DEPTH, "f.labels.clear();")], "expected a direct emission call"),
    ([(DEPTH, "f.labels[0] = 1;")], "expected a scalar field update"),
    ([(FIRST, "    defer control(f, 11);")], "expected a direct emission call"),
    ([("record(f, opcode, 0);", "record(f, opcode, f.depth);")], "expected scalar names or literals"),
    ([(BRANCH, "if kind == 3 { target(f, 4); }"), ("fn target", "recursive fn target")], "table access in an update"),
    ([(BRANCH, "let at = saved(f, kind);"),
      ("fn target(", "inline fn saved(f: Body&, value: i64) -> i64 {\n    let at = f.code.len; record(f, value, 0);\n"
                     "    byte(f.code, value); return at;\n}\nfn target(")], "expected a direct emission call"),
]
# One changed instruction each, and the lemma that has to fail.
CHANGES = {"cg_end": {
    "logged": [("event opcode", "410b2107", "410c2107"), ("event operand", "2103410021072003", "2103410121072003")],
    "silent": [("written byte", "410b2103", "410c2103"), ("longer list", "200341016b21034208210a", "200341016a21034208210a"),
               ("another row size", "4208210a20022802082802002204ad", "4207210a20022802082802002204ad"),
               ("another field", "41156a410410fd17", "41096a410410fd17")],
}, "cg_begin": {
    "logged": [("event opcode", "2005a741ff0171210c", "2005a741fe0171210c"), ("event operand", "4100210c2008", "4101210c2008")],
    "silent": [("written byte", "20022104", "20012104"), ("next serial", "42017c2104", "42027c2104"),
               ("another table", "41156a410410fd17", "41096a410410fd17"),
               ("another result", "41fb006a410810fd17410810fd1729030021030c00", "41f3006a410810fd17410810fd1729030021030c00")],
}}
# The statement that changes the labels.
LABELS = {"cg_end": 1, "cg_begin": 3}


def edited(changes):
    text = SOURCE.read_text()
    for old, new in changes:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def read(goosew, changes):
    """The error of the capture, if any, and whether the second reader accepts."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "procedures.goose"
        path.write_text(edited(changes))
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        root, = (n["id"] for n in ir["nodes"] if n["kind"] == 3 and words[n["token"]] == "target")
        model = subprocess.run([ROOT / "gooxedo", "model", "--library", path, "target"], capture_output=True)
        try:
            capture.capture_root(ir, root)
        except ValueError as error:
            return str(error), model.returncode == 0
        return None, model.returncode == 0


def sources(goosew):
    trials = [(c, None) for c in ACCEPTED] + REFUSED
    with ThreadPoolExecutor(4) as pool:
        for (changes, why), (error, second) in zip(trials, pool.map(lambda t: read(goosew, t[0]), trials)):
            if why is None:
                assert error is None and second, (changes, error, second)
            else:
                assert error and why in error and not second, (changes, error, second)
    print("Read", len(ACCEPTED), "procedures and refused", len(REFUSED), "edited copies")


def bodies():
    """Wrong plans fault, and the honest form of each body still runs."""
    with tempfile.TemporaryDirectory() as work:
        for file in [*(ROOT / "src").glob("*.bend"), ROOT / "tests/ProcedureCases.bend"]:
            shutil.copyfile(file, Path(work) / file.name)
        result = subprocess.run(["bend", "ProcedureCases.bend"], cwd=work, capture_output=True, text=True)
        assert result.returncode == 0 and "ALL PROOFS CHECK" in result.stdout, result.stdout + result.stderr
    print("Replayed the compiled bodies of tests/ProcedureCases.bend")


def audited(folder, receipt):
    """The audit derives the effects again and bounds the reservations."""
    evidence, target = json.loads((folder / "capture.json").read_bytes()), receipt["wasm"]

    def audit(evidence, target):
        root = evidence["functions"][0]
        fields = root["projected"]["observed"]
        kernel.audit_procedure(evidence, root, root["emission"], [(0, fields)], fields, target)

    def refused(why, evidence, target):
        try:
            audit(evidence, target)
        except ValueError as error:
            assert why in str(error), error
        else:
            raise AssertionError("accepted " + why)

    audit(evidence, target)
    effect = evidence["functions"][0]["emission"]
    events, code = effect["events"], effect["code"]
    pops, pushes = effect["pops"], effect["pushes"]
    moved, = pops + pushes
    for key, value in [("allocates", True), ("procedure", 1), ("code", events), ("events", code), ("code", moved),
                       ("pops", pushes), ("pops", [moved, events]), ("pushes", pops), ("stores", [code]), ("rows", []),
                       ("rows", [[events, 0]]), ("rows", [[events, 1], [code, 1]]), ("rows", [[events, 1], [events, 1]]),
                       ("calls", None), ("extra", 1)]:
        changed = copy.deepcopy(evidence)
        changed["functions"][0]["emission"][key] = value
        refused("invalid emission procedure", changed, target)
    for key, value in [("function", 0), ("function", len(evidence["functions"])), ("kind", "other"), ("fields", [4000])]:
        changed = copy.deepcopy(evidence)
        changed["functions"][0]["emission"]["calls"][0][key] = value
        refused("invalid call in an emission procedure", changed, target)
    plan = target["procedure"]
    for key, value in [("depth", -1), ("depth", 256), ("room", plan["room"] + 1), ("stack", -1), ("stack", 8192),
                       ("rows", [[5, 1]]), ("rows", [[0, 0]]), ("rows", [[0, 256]]), ("rows", [[0, 1], [0, 1]]), ("extra", 1)]:
        refused("invalid reservation", evidence, {**target, "procedure": {**plan, key: value}})
    for key, value in [("spare_bytes", 0), ("spare_lengths", []), ("reserved_rows", 1), ("emission_sites", []), ("procedure", None)]:
        refused("invalid reservation", evidence, {**target, key: value})
    print("Rejected changed effects, calls and reservations")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    statements = list(capture.chain(capture.ReadTable(nodes), nodes[nodes[root]["right"]]["first"]))
    fields = body.projected["fields"]
    labels = nodes[statements[LABELS[receipt["function"]]]["first"]]
    call = nodes[statements[0]["first"]]
    # Another field of the same type, a dropped statement, another record.
    reject_ir(ir, root, [(labels, "symbol", fields[body.emission["code"]]), (labels, "left", labels["id"]),
                         (statements[0], "next", statements[0]["id"]), (call, "symbol", labels["symbol"])])
    audited(folder, receipt)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder], check=True)
    for goal, cases in CHANGES[receipt["function"]].items():
        reject_wasm(folder, receipt, cases, goal, isolated=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    if sys.argv[1:]:
        check(Path(sys.argv[1]))
    else:
        sources(os.environ.get("GOOSEW", "goosew"))
        bodies()
