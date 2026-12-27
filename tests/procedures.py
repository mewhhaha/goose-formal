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
# Another record beside the written one. The body only reads it.
BEFORE, AFTER = [("fn target(f: Body&, ", f"fn target({pair}, ") for pair in ("p: const Prog&, f: Body&", "f: Body&, p: const Prog&")]
PLAIN = ("fn target(f: Body&, ", "fn target(f: Body&, p: Prog&, ")
HIGH = ("depth: i64 }", "depth: i64, high: u32 }")
ACCEPTED = [
    [],
    [(BRANCH, "if kind == 4 { return; }\n    " + BRANCH)],
    [(POP, "    if kind == 9 { control(f, 1); return; }\n" + POP)],
    # A path may return from a branch inside a branch. Every other path goes on with the same statements.
    [(BRANCH, "if kind < 9 { if kind == 4 { return; } let at = f.depth; control(f, at); }\n    let n = f.depth; control(f, n);")],
    [(BRANCH, "if kind < 9 { if kind == 4 { return; } else { control(f, 6); return; } }")],
    # A saved length keeps its value while the buffer grows.
    [(FIRST, "    let n = f.code.len;\n" + FIRST + "\n    f.depth = n;")],
    [(DEPTH, "f.depth = f.code.len;")],
    [(DEPTH, "f.depth = f.labels[0];")],
    [(DEPTH, "f.record_events = false;")],
    [(BRANCH, "if kind == 3 { let n = f.depth; control(f, n); }")],
    # Bytes come first, as in a writer of one byte field.
    [(FIRST, "    byte(f.code, 1);")],
    # Calls inside an expression. The operands keep their source order around the calls.
    [(DEPTH, "f.depth = f.depth + deeper(f, kind);")],
    [(DEPTH, "f.depth = deeper(f, 1) + deeper(f, kind);")],
    [(DEPTH, "f.depth = (deeper(f, 1) + f.depth) + deeper(f, 1);")],
    [(BRANCH, "if deeper(f, 1) + f.depth < deeper(f, 2) { control(f, 5); }")],
    [(BRANCH, "if kind == 3 && deeper(f, 2) < 4 { control(f, 5); }")],
    [(BRANCH, "if deeper(f, 2) < 4 || f.depth == kind { control(f, 5); }")],
    [("f.labels.push(kind)", "f.labels.push(deeper(f, deeper(f, 1)))")],
    [BEFORE, (DEPTH, "f.depth = f.depth + p.limit;")],
    [AFTER, (BRANCH, "if kind < p.sizes.len { control(f, p.sizes[0]); }")],
    [PLAIN, (DEPTH, "f.depth = p.sizes[0];")],
    [BEFORE, (DEPTH, "f.depth = sized(p, f, 2) + f.depth;")],
    [AFTER, ("f.labels.push(kind)", "f.labels.push(sized(p, f, 2))")],
]
# Read one statement at a time, because no shape of a code emitter fits.
ROW = ("record(f, opcode, 0);", "record(f, opcode, f.depth);")
STEPPED = [
    # A local number may change before a call reads it.
    [(FIRST, "    var n: i64 = 1;\n    n = n + 1;\n    control(f, n);")],
    [ROW],
    [("    byte(f.code, opcode);", "    byte(f.spare, opcode);")],
    [(DEPTH, "f.labels.clear();")],
    # Nothing is recorded.
    [(FIRST, "    byte(f.code, 1);"), (BRANCH, "if kind == 3 { byte(f.code, 2); }")],
    # A callee names a length before it records.
    [(BRANCH, "let at = saved(f, kind);"),
     ("fn target(", "inline fn saved(f: Body&, value: i64) -> i64 {\n    let at = f.code.len; record(f, value, 0);\n"
                    "    byte(f.code, value); return at;\n}\nfn target(")],
    [ROW, (BRANCH, "if kind < f.events.len { f.events[kind].start += 1; f.events[kind].operand = f.code.len as i32; }")],
]
# Both readers distinguish a second output even beside an emitted byte
# stream. The kernel still refuses to prove that combination.
JOINED = [
    ([PLAIN, (DEPTH, "p.limit = 2;")], ("stores", 6)),
    ([PLAIN, (DEPTH, "p.sizes.push(1);")], ("pushes", 7)),
    ([PLAIN, (DEPTH, "raised(p, f);"),
      ("fn target(", "inline fn raised(p: Prog&, f: Body&) { control(f, 3); p.limit = 2; }\nfn target(")], ("stores", 6)),
]
# Every copy is a valid program. Both readers have to refuse it.
REFUSED = [
    ([ROW, (DEPTH, "f.events.push(Event { start: deeper(f, 1) as i32, operand: kind as i32, opcode: kind as u8 });")], "unsupported push initializer"),
    ([ROW, (BRANCH, "if kind < f.events.len { f.events[kind].start = deeper(f, 1) as i32; }")], "effect in an assignment to a row"),
    ([ROW, (BRANCH, "if kind < f.events.len { f.events[kind].start += 1; f.events[deeper(f, 1)].operand = 1; }")], "nested record emission"),
    ([ROW, (BRANCH, "if kind < f.events.len { let e: const Event& = f.events[kind]; f.events.push(Event { start: kind as i32, operand: kind as i32, opcode: kind as u8 }); f.depth = e.start as i64; }")], "a row is borrowed from a table that changes"),
    ([ROW, (BRANCH, "if kind < f.events.len { f.events[kind].start += deeper(f, 1) as i32; }")], "effect in an assignment to a row"),
    ([SECOND], "expected records of different types"),
    ([PLAIN, (DEPTH, "p.sizes[0] = 1;")], "table access in an update"),
    ([BEFORE, (BRANCH, "while deeper(f, 1) < 9 { control(f, 5); }")], "expected a direct emission call"),
    ([(DEPTH, "f.depth += deeper(f, 1);")], "effect in a compound assignment"),
    # A slice before the call would have the length from after it.
    ([(DEPTH, "f.depth = measured(f.code[..], deeper(f, 1));"),
      ("fn target(", "inline fn measured(xs: const u8[:], value: i64) -> i64 { return xs.len + value; }\nfn target(")],
     "expected a number before an effect"),
    # The low half of a joined number, read before the call.
    ([(DEPTH, "f.depth = ((f.high as u64) << 32 | (deeper(f, 1) as u32)) as i64;"), HIGH], "effect in a joined number"),
    ([(DEPTH, "f.depth = f.labels[deeper(f, 1)];")], "nested record emission"),
    ([(DEPTH, "f.depth = (if kind == 1 { deeper(f, 1) } else { 2 });")], "nested record emission"),
    ([SECOND, ("control(f, 11)", "control(other, 11)")], "table access in an update"),
    ([SECOND, ("f.labels.push", "other.labels.push")], "table access in an update"),
    ([SECOND, ("f.labels.pop", "other.labels.pop")], "table access in an update"),
    ([SECOND, (DEPTH, "other.depth = f.depth + 1;")], "table access in an update"),
    ([(FIRST, "    let g: Body& = f;\n    control(g, 11);")], "expected an immutable i64 name"),
    ([(POP, POP + "    byte(f.spare, 1);\n")], "different output fields"),
    ([(POP, "    f.depth = f.labels.pop();\n")], "unsupported builtin call"),
    ([("f.labels.push(kind)", "f.labels.push(f.labels.pop())")], "unsupported builtin call"),
    ([(BRANCH, "while f.depth < 3 { control(f, 5); f.depth = f.depth + 1; }")], "expected a direct emission call"),
    ([(DEPTH, "f.labels[0] = 1;")], "expected a scalar field update"),
    ([(FIRST, "    defer control(f, 11);")], "expected a direct emission call"),
    ([(BRANCH, "if kind == 3 { target(f, 4); }"), ("fn target", "recursive fn target")], "table access in an update"),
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
}, "cg_mark_publications": {
    "reached": [("event opcode", "4123210c2008", "4124210c2008"), ("event operand", "410b210c2008410410", "410c210c2008410410"),
                ("written byte", "41006a210c4123210d", "41006a210c4124210d"), ("local type", "0042fe0021", "0042fd0021")],
    "returned": [("another result", "427f2102", "427e2102"), ("another flag", "41eb026a", "41ea026a")],
}}
# The statement that changes the labels.
LABELS = {"cg_end": 1, "cg_begin": 3}


def edited(changes):
    text = SOURCE.read_text()
    for old, new in changes:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def read(goosew, changes, joined=None):
    """The error of the capture, if any, and whether the second reader accepts."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "procedures.goose"
        path.write_text(edited(changes))
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        root, = (n["id"] for n in ir["nodes"] if n["kind"] == 3 and words[n["token"]] == "target")
        model = subprocess.run([ROOT / "gooxedo", "model", "--library", path, "target"], capture_output=True)
        try:
            evidence = capture.capture_root(ir, root).evidence
        except ValueError as error:
            return str(error), model.returncode == 0
        if joined is not None:
            entry = evidence["functions"][0]
            emission = entry["emission"]
            assert emission["joined"] == [0, 1] and emission["code"] == 2, emission
            effect, field = joined
            assert field in emission[effect], emission
            groups = [(0, record["observed"]) for record in capture.projected_records(entry)]
            kernel.audit_procedure(evidence, entry, emission, groups, None)
            # The code goes to the field that the source writes it to, in this list of the fields of both records.
            for code in (1, 3):
                try:
                    kernel.audit_procedure(evidence, entry, {**emission, "code": code}, groups, None)
                except ValueError:
                    continue
                raise AssertionError(f"accepted the code in field {code} of joined records")
        return None, model.returncode == 0


def sources(goosew):
    trials = [(c, None, None) for c in ACCEPTED + STEPPED]
    trials += [(c, None, effect) for c, effect in JOINED] + [(c, why, None) for c, why in REFUSED]
    with ThreadPoolExecutor(4) as pool:
        results = pool.map(lambda t: read(goosew, t[0], t[2]), trials)
        for (changes, why, _), (error, second) in zip(trials, results):
            if why is None:
                assert error is None and second, (changes, error, second)
            else:
                assert error and why in error and not second, (changes, error, second)
    print("Read", len(ACCEPTED) + len(STEPPED) + len(JOINED), "procedures and refused", len(REFUSED), "edited copies")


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
        groups = [(0, record["observed"]) for record in capture.projected_records(root)]
        kernel.audit_procedure(evidence, root, root["emission"], groups, target)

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
    # A record beside the written one is only read.
    for value in [0, 2, -1, None, True] if "written" in effect else []:
        changed = copy.deepcopy(evidence)
        changed["functions"][0]["emission"]["written"] = value
        refused("invalid written record", changed, target)
    for key, value in [("function", 0), ("function", len(evidence["functions"])), ("kind", "other"), ("fields", [4000])]:
        changed = copy.deepcopy(evidence)
        changed["functions"][0]["emission"]["calls"][0][key] = value
        refused("invalid call in an emission procedure", changed, target)
    plan = target["procedure"]
    for key, value in [("depth", -1), ("depth", 256), ("room", plan["room"] + 1), ("stack", -1), ("stack", 8192),
                       ("rows", [[5, 1]]), ("rows", [[0, 0]]), ("rows", [[0, 256]]), ("rows", [[0, 1], [0, 1]]), ("extra", 1)]:
        refused("invalid reservation", evidence, {**target, "procedure": {**plan, key: value}})
    for key, value in [("spare_bytes", 0), ("spare_lengths", [0]), ("reserved_rows", 1), ("emission_sites", []), ("procedure", None)]:
        refused("invalid reservation", evidence, {**target, key: value})
    print("Rejected changed effects, calls and reservations")


def beside(folder):
    """A procedure that reads one record and writes another."""
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    apart, = (line for line in receipt["assumptions"] if "the only one that is written" in line)
    assert "disjoint from every other record parameter" in apart
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    choice, record, *_ = capture.chain(capture.ReadTable(nodes), nodes[nodes[root]["right"]]["first"])
    given = nodes[record["first"]]
    params = list(capture.chain(capture.ReadTable(nodes), nodes[root]["first"]))
    # The other record, a statement that never ends, two records of one type.
    reject_ir(ir, root, [(given, "symbol", params[0]["symbol"]), (choice, "next", choice["id"]),
                         (params[0], "type_id", params[1]["type_id"])])
    audited(folder, receipt)
    subprocess.run(["node", Path(__file__).with_name("publications.mjs"), folder], check=True)
    for goal, cases in CHANGES[receipt["function"]].items():
        reject_wasm(folder, receipt, cases, goal)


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
        reject_wasm(folder, receipt, cases, goal)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    if sys.argv[1:]:
        check(Path(sys.argv[1]))
    else:
        sources(os.environ.get("GOOSEW", "goosew"))
        bodies()
