"""Check the proofs that end at an unproved call, and that none of them counts.

A function such as cg_fail ends by passing an error to diagnose, which has no
proof yet. examples/open_calls.json lists these functions. They must not enter
the plan of proved functions, a complete call group or the coverage manifest.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel, modulecheck
from trusted.capture import capture_root
from trusted.layout import audit_layout, layout

CLI = ROOT / "gooxedo"
PLAN = ROOT / "examples/open_calls.json"
COMPILER = ROOT / "examples/compiler.json"


def refuse(reason, *command):
    run = subprocess.run(command, capture_output=True, text=True)
    if not run.returncode or reason not in run.stderr:
        raise AssertionError(f"expected {reason!r}: {run.stdout[-300:]}{run.stderr[-600:]}")


def plans(main):
    """A plan entry has to name the open call, and complete proofs stay apart."""
    entries = json.loads(PLAN.read_text())
    listed = {(e["function"], e["module"]) for e in entries}
    assert all(e["assumes"] == "diagnose" for e in entries)
    assert not any("assumes" in e or (e["function"], e.get("module")) in listed for e in json.loads(COMPILER.read_text()))
    fail = {"function": "cg_fail", "module": "codegen.goose", "auto": True}
    plain = {"function": "gp_barrier", "module": "parallel.goose", "auto": True}
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
        path = Path(directory) / "plan.json"
        for plan, reason in [
            ([fail], "is proved only up to its call of diagnose"),
            ([fail | {"assumes": "warn"}], "is proved only up to its call of diagnose"),
            ([plain | {"assumes": "diagnose"}], "does not call diagnose"),
            ([plain, fail | {"assumes": "diagnose"}], "a plan of complete proofs cannot list"),
        ]:
            path.write_text(json.dumps(plan))
            refuse(reason, CLI, "batch", main, path, "--wasm", "-O2", "--coverage", main.parent)
        complete, partial = Path(directory) / "complete.json", Path(directory) / "partial.json"
        complete.write_text(json.dumps([plain]))
        partial.write_text(json.dumps([fail | {"assumes": "diagnose"}]))
        refuse("a plan of complete proofs cannot list", CLI, "batch", main, complete, partial, "--wasm", "-O2",
               "--coverage", main.parent)
    refuse("is proved only up to its call of diagnose", CLI, "model", "--library", main, "cg_fail",
           "--module", main.parent / "codegen.goose")
    print("Rejected plans that hide an unproved call or mix it with complete proofs")


def counted(module, output):
    """The archive lists the proofs without counting or grouping them."""
    archive = json.loads(module.read_bytes())
    entries, count = archive["functions"], len(json.loads(PLAN.read_text()))
    assert len(entries) == count and all(e["assumes"] == ["diagnose"] for e in entries)
    assert "\nChecked 0/" in output and f"\n{count} more only for inputs that reach no unproved call, not counted\n" in output, output[-600:]
    assert output.count("Incomplete, holds only up to the call of diagnose") == count
    try:
        modulecheck.call_obligations(module.parent, archive, group=True)
    except ValueError as error:
        assert str(error).count("ends at an unproved call of diagnose") == count, error
    else:
        raise AssertionError("an unproved call passed the group check")
    refuse("proofs that end at an unproved call: ", sys.executable, ROOT / "tools/manifest.py", module)
    # Leaving the call out of the archive must not help.
    raw = module.read_bytes()
    for entry in entries:
        del entry["assumes"]
    module.write_text(json.dumps(archive))
    try:
        refuse("module receipt / functions mismatch", CLI, "replay", module, "--kernel-only")
    finally:
        module.write_bytes(raw)
    print("Counted none of", count, "proofs that end at an unproved call")


def signature(folder, receipt):
    """The kernel audit finds the reporter again from the captured source."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig, target = json.loads(raw), *json.loads(json.dumps([receipt["signature"], receipt["wasm"]]))
        if change:
            change(cap["functions"], sig, target)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], target)

    def report(value):
        def change(functions, sig, _):
            functions[0]["report"] = sig["report"] = value
        return change

    def omit(functions, sig, target):
        del functions[0]["report"], sig["report"], target["report"]

    audit()
    root = json.loads(raw)["root"]
    changes = [
        ("omitted report", omit), ("report missing from the receipt", lambda f, s, t: s.pop("report")),
        ("report missing from the capture", lambda f, s, t: f[0].pop("report")),
        ("report missing from the target", lambda f, s, t: t.pop("report")),
        ("report to the function itself", report(root)), ("report to an absent function", report(-1)),
        ("Boolean report", report(True)),
    ]
    for label, change in changes:
        try:
            audit(change)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {label}")
    alone(raw, receipt["wasm"])
    data = (folder / "Module.wasm").read_bytes()
    functions = json.loads(raw)["functions"]
    audit_layout(data, receipt["wasm"], functions)
    parsed, target = layout(data), receipt["wasm"]
    quoted = {e["function_index"] for e in [target, *target.get("callees", [])]}
    kind = parsed.body(target["report"])[1]
    other = next(i for i in range(target["report"] + 1, target["report"] + 99) if i not in quoted and parsed.body(i)[1] != kind)
    layouts = [("quoted reporter", lambda t: t["callees"].append(t["callees"][0] | {"function_index": t["report"]})),
               ("reporter with another signature", lambda t: t.update(report=other))]
    if receipt["wasm"].get("static_views"):
        layouts.append(("changed message", lambda t: t["static_views"][0]["bytes"].reverse()))
    for label, change in layouts:
        target = json.loads(json.dumps(receipt["wasm"]))
        change(target)
        try:
            audit_layout(data, target, functions)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes) + len(layouts), "changes to the error report of", receipt["function"])


# Evidence of any effect other than the report.
EFFECTS = """reference writer product receiver link revision emission guarded_push edit_append extension walk walks span
stores resized rewrites rebuild keyed output trace fold descent descent_query deep nest rounds inner_walk word_cell
offset_ref row_argument append_field collected row_search float_frame same""".split()


def alone(raw, wasm):
    """The report check refuses every other effect without help from other checks."""
    def verdict(change=lambda cap, root, target: None):
        cap, target = json.loads(raw), json.loads(json.dumps(wasm))
        change(cap, cap["functions"][0], target)
        try:
            kernel.audit_report(cap, target)
        except ValueError as error:
            return str(error)

    def field(key, value):
        return lambda cap, root, target: root.update({key: value})

    def renamed(cap, root, target):
        node = next(n for n in cap["nodes"] if n["id"] == root["report"])
        next(t for t in cap["tokens"] if t["id"] == node["token"])["text"] = "warn"

    def table(key):
        return lambda cap, root, target: root["projected"]["observed"].append({"table": {key: True}})

    def callee(**change):
        return lambda cap, root, target: cap["functions"].append(root | change)

    assert verdict() is None and verdict(callee(root=-7)) is None
    params = json.loads(raw)["functions"][0]["params"]
    report = json.loads(raw)["functions"][0]["report"]
    changes = [(key, field(key, 1)) for key in EFFECTS] + [(f"table {key}", table(key)) for key in ("append", "revise", "grow")] + [
        ("another reporter", renamed), ("captured reporter", callee(root=report)),
        ("callee with another reporter", callee(root=-7, report=-8)), ("report to a missing function", field("report", -1)),
        ("other results", field("results", [1])), ("record after another parameter", field("params", [5, *params])),
        ("record passed twice", field("params", [*params, params[0]])),
        ("missing record", lambda cap, root, target: root.pop("projected")),
        ("target without the report", lambda cap, root, target: target.pop("report")),
    ]
    for label, change in changes:
        assert verdict(change) == "invalid error report", label
    unlisted = [("root", lambda cap, root, target: (root.pop("report"), target.pop("report"))),
                ("target", lambda cap, root, target: root.pop("report")),
                ("callee", lambda cap, root, target: (callee(root=-7)(cap, root, target), root.pop("report"), target.pop("report")))]
    assert verdict(unlisted[0][1]) is None
    for label, change in unlisted[1:]:
        assert verdict(change) == "unlisted error report", label


def marked(folder):
    """A saved proof cannot lose its mark, even when only the kernel runs."""
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
        case = Path(directory) / "proof"
        shutil.copytree(folder, case)
        path = case / "receipt.json"
        receipt = json.loads(path.read_bytes())
        del receipt["assumes"]
        path.write_text(json.dumps(receipt))
        refuse("unproved call", CLI, "replay", path, "--kernel-only")
    print("Rejected a saved proof without its mark")


LOOPS = """import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

def report_as(record: Nat, tail: W.Code) -> W.Code:
  W.Step{W.Get{record},W.Step{W.Get{1n},W.Step{W.Get{2n},W.Step{W.DeadCall{W.Groups{6n,1n}},tail}}}}

def reached(f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,rest,st}: S.Good{S.Word{1n}}
    case _: S.Fault{}

# The state of a body that has opened a frame.
def framed(sp: W.Slot) -> S.Value:
  s : W.Stack = W.Push{W.Packed{100n,1n,[65n]},W.Push{W.Long{7n},W.Push{W.Record{8n,0n,W.Unknown{}},W.EmptyStack{}}}}
  reached(W.report_call(W.Groups{6n,1n},s,W.BaseLocals{},W.Plain{sp}))

def report(tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Step{W.Get{2n},W.Step{W.DeadCall{W.Groups{6n,1n}},tail}}}}

def load(tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Load64{},W.Step{W.Set{1n},tail}}}

def spin(body: W.Code) -> W.Code:
  W.Block{W.Loop{W.Step{W.Get{1n},W.Step{W.Const64{5n},W.Step{W.Add64{},W.Step{W.Set{3n},body}}}},W.End{}},
    W.Step{W.Get{1n},W.End{}}}

def leave() -> W.Code:
  W.Step{W.Br{1n},W.End{}}

def inputs(x: Nat, t: Nat, +msg: List<&2,Nat>, ptr: Nat, r: Nat) -> W.Locals:
  W.SetAt{2n,W.Packed{ptr,S.count(msg),msg},W.SetAt{1n,W.Long{t},
    W.SetAt{0n,W.Record{r,0n,W.Cell{0n,W.Long{x},W.Unknown{}}},W.BaseLocals{}}}}

def run(code: W.Code) -> S.Value:
  W.run_reported(code,inputs(9n,7n,[65n],100n,8n),4096n,134n)

def other(r: Nat, +x: Nat, t: Nat, +msg: List<&2,Nat>, ptr: Nat) -> W.Locals:
  W.SetAt{4n,W.Record{r,0n,W.Cell{0n,W.Long{x},W.Unknown{}}},inputs(x,t,msg,ptr,8n)}

def run_other(r: Nat, target: Nat) -> S.Value:
  W.run_reported(report_as(4n,W.Step{W.Const64{3n},W.End{}}),other(r,9n,7n,[65n],100n),4096n,target)

def event(result: Nat) -> S.Value:
  S.Good{S.Pair{S.Pair{S.Pair{S.Word{7n},S.View{0n,1n,[65n]}},S.Bit{True{}}},S.Word{result}}}
"""
RUNS = [
    ("constant", "report(W.Step{W.Const64{3n},W.End{}})", "event(3n)"),
    ("local", "report(W.Step{W.Get{1n},W.End{}})", "event(7n)"),
    ("read", "report(load(W.Step{W.Get{1n},W.End{}}))", "S.Fault{}"),
    ("read_in_loop", "report(spin(load(leave())))", "S.Fault{}"),
    ("loop", "report(spin(leave()))", "S.Fault{}"),
    ("report_in_loop", "spin(report(leave()))", "S.Fault{}"),
    ("two_reports", "report(report(W.Step{W.Const64{3n},W.End{}}))", "S.Fault{}"),
    ("read_before_loop", "spin(load(leave()))", "S.Good{S.Pair{S.Bit{True{}},S.Word{9n}}}"),
]


def loops():
    """Nothing reads the old record behind a report, not even in a loop."""
    def verdict(runs, call="run({})"):
        with tempfile.TemporaryDirectory() as work:
            for name in ("Bits", "Signed", "Semantics", "Wasm"):
                shutil.copyfile(ROOT / "src" / f"{name}.bend", Path(work) / f"{name}.bend")
            laws = [f"law {n}:\n  {{{call.format(code)} == {result} : S.Value}}\n\ndef {n}():\n  {{==}}\n" for n, code, result in runs]
            (Path(work) / "Loops.bend").write_text("\n".join([LOOPS, *laws]))
            return subprocess.run(["bend", "Loops.bend", "--verdict"], cwd=work, capture_output=True, text=True)

    run = verdict(RUNS)
    assert not run.returncode, run.stdout[-900:] + run.stderr[-900:]
    wrong = verdict([("read_in_loop", RUNS[3][1], "event(9n)")])
    assert wrong.returncode and "Location: read_in_loop" in wrong.stdout + wrong.stderr
    # The report goes to the given record and routine, with no frame open.
    exact = [("same_record", "run_other(8n,134n)", "event(3n)"), ("other_record", "run_other(16n,134n)", "S.Fault{}"),
             ("other_routine", "run_other(8n,136n)", "S.Fault{}"),
             ("closed_frame", "framed(W.Saved{})", "S.Good{S.Word{1n}}"), ("open_frame", "framed(W.Long{5n})", "S.Fault{}")]
    import local_text
    exact.extend(local_text.cases())
    run = verdict(exact, "{}")
    assert not run.returncode, run.stdout[-900:] + run.stderr[-900:]
    print("Checked", len(RUNS) + len(exact), "short bodies with a report")


def chain(nodes, i):
    while i >= 0:
        yield nodes[i]
        i = nodes[i]["next"]


def source(folder):
    """No statement can follow the report, and its arguments are in the tree."""
    ir, root, body = checked_rows(folder)
    nodes, symbols = ir["nodes"], ir["symbols"]
    call, = (n for n in nodes.values() if n["kind"] == 20 and symbols[n["symbol"]]["node"] == body.report)
    record, token, message = chain(nodes, call["first"])
    reject_ir(ir, root, [
        (call, "type_id", 5), (call, "first", -1), (call, "next", call["id"]), (call, "coerced_type", 5),
        (record, "symbol", token["symbol"]), (token, "type_id", 12), (token, "next", -1), (message, "type_id", 5),
    ])
    tree = body.modules()["Capture.bend"]
    # The node instead of the token found for it.
    params = list(chain(nodes, nodes[root]["first"]))
    prior, token["symbol"] = token["symbol"], params[1]["symbol"]
    assert prior != token["symbol"] and capture_root(ir, root).modules()["Capture.bend"] != tree
    token["symbol"] = prior
    # Any other name for the reporter leaves an ordinary void call.
    name = ir["tokens"][nodes[body.report]["token"]]
    prior, name["text"] = name["text"], "diagnose_again"
    try:
        capture_root(ir, root)
    except ValueError:
        pass
    else:
        raise AssertionError("ended a proof at another function")
    name["text"] = prior
    assert capture_root(ir, root).modules()["Capture.bend"] == tree


SMALL = """struct Program { rows: i64[:], n: i64 }
fn diagnose(p: Program&, token: i64, message: u8[:]) { p.n = token + message.len; }
fn fail(p: Program&, row: i64) { if row < 0 { diagnose(p, row, "no row"); } }
fn first(p: Program&, row: i64) -> i64 { if row < 0 { diagnose(p, row, "no row"); return -1; } return row; }
"""
SHAPES = [
    ("fail(p, row);", None),
    ("if row == 3 { return; } let next = row + 0; fail(p, next);", None),
    ("fail(p, row); fail(p, row);", "error report"),
    ("fail(p, row); p.n = 1;", "error report"),
    ("p.n = 1; fail(p, row);", ""),
    ("if row > 0 { fail(p, row); } p.n = 1;", ""),
    ("while row > 3 { fail(p, row); }", ""),
    ('var s: u8[>..] = []; s.append("x"); diagnose(p, s.len, s);', None),
    ('var s: u8[>..] = []; if row >= 0 { s.append("x"); } diagnose(p, s.len, s);', None),
    ('var s: u8[>..] = []; s.append("a"); if s.len > 0 { s.append("x"); } else { s.append("z"); } diagnose(p, s.len, s);', None),
    ('var s: u8[>..] = []; if row != 0 { if row >= 0 { s.append("a"); } else { s.append("b"); } } '
     'if s.len != 0 { s.append("c"); } diagnose(p, s.len, s);', None),
    ('var s: u8[>..] = []; if row >= 0 { s.clear(); } diagnose(p, row, s);', ""),
    ('var s: u8[>..] = []; if row >= 0 { s.append("x"); } else { p.n = row; } diagnose(p, row, s);', ""),
    ('var s: u8[>..] = []; if row >= 0 { diagnose(p, row, s); } diagnose(p, row, s);', ""),
    ('var s: u8[>..] = []; if row >= 0 { s.append(s[0..1]); } diagnose(p, row, s);', ""),
    ('var s: u8[>..] = [65]; s.append("x"); diagnose(p, s.len, s);', ""),
    ('var s: u8[>..] = []; s.append("x"); s.clear(); diagnose(p, row, s);', ""),
    ('var s: u8[>..] = []; s.append("x"); diagnose(p, row, s); s.clear();', ""),
]
RESULTS = [
    ("diagnose(p, row, \"x\"); return 0;", None),
    ("diagnose(p, row, \"x\"); return p.n;", "expected a fixed result after an error report"),
    ("diagnose(p, row, \"x\"); return row + 1;", "expected a fixed result after an error report"),
]


def shapes():
    """The report is the last effect, and nothing is read behind it."""
    cases = [("", *c) for c in SHAPES] + [(" -> i64", *c) for c in RESULTS]
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "shapes.goose"
        goosew = os.environ.get("GOOSEW") or "goosew"
        for result, body, reason in cases:
            path.write_text(f"{SMALL}fn edit(p: Program&, row: i64){result} {{ {body} }}\n")
            run = subprocess.run([CLI, "model", "--library", path, "edit", "--assumes", "diagnose"],
                                 capture_output=True, text=True)
            if (run.returncode == 0) != (reason is None) or (reason and reason not in run.stderr):
                raise AssertionError(f"{body}: {run.stdout[-300:]}{run.stderr[-600:]}")
            # The command stops at the first reader. Ask the other one too.
            tables = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
            names = {t["id"]: t["text"] for t in tables["tokens"]}
            root = next(n["id"] for n in tables["nodes"] if n["kind"] == 3 and names[n["token"]] == "edit")
            try:
                captured = capture_root(tables, root).report is not None
            except ValueError as error:
                captured = False
                assert reason is not None and reason in str(error), (body, error)
            assert captured == (reason is None), body
    print("Rejected", sum(c[2] is not None for c in cases), "effects or reads beside an error report")


def replayed(module):
    """A full replay derives the missing backend of region_sum again."""
    entry, = (e for e in json.loads(module.read_bytes())["functions"] if e["function"] == "region_sum")
    folder = module.parent / f"function-{entry['root']}"
    path = folder / "receipt.json"
    assert not (Path(json.loads(path.read_bytes())["proofs"]) / "BACKEND.bend").exists() and (folder / "BACKEND.bend").is_file()
    run = subprocess.run([CLI, "replay", path], capture_output=True, text=True)
    assert not run.returncode, run.stdout[-900:] + run.stderr[-900:]
    print("Replayed region_sum with its derived backend")


def mutations(folder, receipt):
    # Local 3 holds the token, local 1 the node. Function 136 has the type of diagnose.
    reject_wasm(folder, receipt, [
        ("node reported as the token", "200320021086", "200120021086"),
        ("wrong token without a node", "427f2103", "427e2103"),
        ("node zero left out", "200142005904", "200142005504"),
        ("wrong column", "41146a4104", "41186a4104"),
        ("another reporter", "20021086010b", "20021088010b"),
    ])


def check(main):
    loops()
    plans(main)
    shapes()
    run = subprocess.run([CLI, "batch", main, PLAN, "--coverage", main.parent, "--wasm", "-O2"],
                         capture_output=True, text=True)
    assert not run.returncode, run.stdout + run.stderr[-2000:]
    module = Path(run.stdout.splitlines()[-1])
    inspect(module, run.stdout)


def inspect(module, output):
    counted(module, output)
    replayed(module)
    import local_text
    functions = json.loads(module.read_bytes())["functions"]
    for name, run in (("diag_tok_err", local_text.check), ("validation_extern_diagnostic", local_text.conditional)):
        entry, = (e for e in functions if e["function"] == name)
        folder = module.parent / f"function-{entry['root']}"
        run(folder, json.loads((folder / "receipt.json").read_bytes()))
    for name in ("cg_fail", "validation_value_type"):
        entry, = (e for e in functions if e["function"] == name)
        folder = module.parent / f"function-{entry['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        signature(folder, receipt)
        if name == "cg_fail":
            marked(folder)
            source(folder)
            mutations(folder, receipt)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
