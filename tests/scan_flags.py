"""Exercise writes to two exclusive records, and reject sources that mix them up."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel

COMMON = [
    ("test another worker flag", "41ee006a", "41ec006a"),
    ("invert the full test", "290300520d00200541960110fd1741ec006a", "290300510d00200541960110fd1741ec006a"),
    ("clear overflow", "4101210720064101", "4100210720064101"),
    ("shift by five", "4204862008", "4205862008"),
    ("lose the increment", "42017c", "42007c"),
    ("load the table from the scan state", "0b0c010b200041f602", "0b0c010b200141f602"),
    ("replace the old bits", "20048421082005", "20048321082005"),
]
CASES = {
    "cg_scan_node_flag": [
        ("invert the tag test", "4200520d00", "4200510d00"),
        ("clear the value flag", "4101210620054101", "4100210620054101"),
        ("mark another flag", "41f2006a", "41f3006a"),
        ("mark another column", "41086a", "41106a"),
    ],
    "cg_scan_symbol_flag": [
        ("change the address tag", "4204520d00", "4203520d00"),
        ("swap the two flags", "41f3006a", "41f4006a"),
        ("compare a wrong owner", "4181016a", "41d4006a"),
        ("write the owner column", "41286a", "41386a"),
    ],
}


def reject(why, action):
    try:
        action()
    except (ValueError, KeyError) as exc:
        assert why in str(exc), exc
    else:
        raise AssertionError(f"accepted {why}")


def sources(folder, ir, root, body):
    nodes = ir["nodes"]
    assert body.stores == [0, 1] and body.receiver is None and body.revision is None
    program = nodes[nodes[root]["first"]]
    scan = nodes[program["next"]]
    names = [n for n in nodes.values() if n["kind"] == 17]
    merge, = (n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 32)
    column = nodes[merge["left"]]
    index = nodes[column["left"]]
    call, = (n for n in nodes.values() if n["kind"] == 20 and n["first"] >= 0
             and nodes[n["first"]]["kind"] == 17 and nodes[n["first"]]["symbol"] == scan["symbol"])
    changes = [
        (merge, "integer", 36), (merge, "symbol", 0), (column, "type_id", 4), (index, "type_id", 5),
        (nodes[merge["right"]], "type_id", 4), (nodes[index["right"]], "type_id", 4),
        (nodes[call["first"]], "symbol", program["symbol"]),
    ]
    changes.extend((n, "symbol", program["symbol"]) for n in names if n["symbol"] == scan["symbol"])
    changes.extend((n, "symbol", scan["symbol"]) for n in names if n["symbol"] == program["symbol"])
    reject_ir(ir, root, changes)


def archives(folder, receipt):
    """The kernel reads the write roles from the declarations, not from the suggested list."""
    name, signature = receipt["function"], receipt["signature"]
    text = (folder / "Proof.bendtt").read_text()
    archived = json.loads((folder / "capture.json").read_bytes())
    target = receipt["wasm"]

    def audit(sig=signature, change=lambda cap: None):
        cap = copy.deepcopy(archived)
        change(cap)
        return lambda: kernel.audit_inputs(text, sig, cap, name, target)

    audit()()
    for stores in ([1, 0], [0], [0, 0], [0, 2], [False, 1], None):
        def select(cap):
            cap["functions"][0]["stores"] = stores
        reject("invalid selection", audit({**signature, "stores": stores}, select)) if stores != [0, 2] else \
            reject("invalid written record index", audit({**signature, "stores": stores}, select))
        reject("signature", audit({**signature, "stores": stores}))
    reject("signature", audit({k: v for k, v in signature.items() if k != "stores"}))

    nodes = {n["id"]: n for n in archived["nodes"]}
    program, scan = archived["functions"][0]["projected"], archived["functions"][0]["projected"]["others"][0]
    params = {n["type_id"]: n["symbol"] for n in nodes.values() if n["kind"] == 4}
    assert program["id"] in params and scan["id"] in params

    def swap(cap):
        for n in cap["nodes"]:
            if n["kind"] == 17 and n["symbol"] == params[program["id"]]:
                n["symbol"] = params[scan["id"]]
    reject("assignment to an exclusive record", audit(change=swap))

    def shared(cap):
        cap["functions"][0]["projected"]["others"][0]["name"] = "const " + scan["name"]
    sig = copy.deepcopy(signature)
    sig["projected"]["others"][0]["name"] = "const " + scan["name"]
    reject("invalid written record index", audit(sig, shared))

    # No source reaches this check, because capture has no such append.
    fields = kernel.leaves

    def appended(*args):
        found = fields(*args)
        for table in (f["table"] for f in found if "table" in f):
            table["append"] = True
        return found
    kernel.leaves = appended
    try:
        reject("invalid table write", audit())
    finally:
        kernel.leaves = fields

    def same(cap):
        cap["functions"][0]["projected"]["others"][0]["id"] = program["id"]
    reject("invalid written record index", audit(change=same))
    print(name, "rejected changed write roles")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    ir, root, body = checked_rows(folder)
    sources(folder, ir, root, body)
    archives(folder, receipt)
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    symbols = receipt["function"] == "cg_scan_symbol_flag"
    reject_wasm(folder, receipt, COMMON + CASES[receipt["function"]],
                "branches" if symbols else "words")


def proven(folder):
    """An element of an integer slice is its own row. The count is read again after the store."""
    receipt = json.loads((folder / "receipt.json").read_bytes())
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    assert body.stores == [0, 1] and body.receiver is None and body.revision is None
    program = nodes[nodes[root]["first"]]
    sink = nodes[program["next"]]
    names = [n for n in nodes.values() if n["kind"] == 17]
    store, = (n for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 22)
    step, = (n for n in nodes.values() if n["kind"] == 36 and n["right"] == -1)
    element = nodes[store["left"]]
    reject_ir(ir, root, [
        (store, "integer", 26), (store, "symbol", 0), (element, "type_id", 4), (element, "third", 0),
        (nodes[store["right"]], "type_id", 4), (nodes[element["right"]], "type_id", 1),
        (step, "integer", 35), (step, "symbol", 0),
        *((n, "symbol", sink["symbol"]) for n in names if n["symbol"] == program["symbol"]),
        *((n, "symbol", program["symbol"]) for n in names if n["symbol"] == sink["symbol"]),
    ])
    evidence = json.loads((folder / "capture.json").read_bytes())
    kernel.stored_fields(evidence)
    for key, value in (("integer", 26), ("symbol", 0), ("right", step["id"])):
        changed = copy.deepcopy(evidence)
        next(n for n in changed["nodes"] if n["id"] == store["id"])[key] = value
        reject("exclusive record", lambda: kernel.stored_fields(changed))
    changed = copy.deepcopy(evidence)
    next(n for n in changed["nodes"] if n["id"] == step["id"])["integer"] = 35
    reject("invalid field assignment", lambda: kernel.stored_fields(changed))
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    reject_wasm(folder, receipt, [
        ("skip both paths", "2d0000450d00200041f602", "2d0000450d01200041f602"),
        ("set another flag", "4280800184", "4280c00084"),
        ("invert the space test", "422088530d00", "422088590d00"),
        ("clear the request", "4101210420", "4100210420"),
        ("address half an element", "a74103746a", "a74102746a"),
        ("save the count", "210320022105", "210320062105"),
        ("lose the increment", "42017c", "42007c"),
    ], "words")


def region(folder):
    """A stored byte is its own row, beside a row of the worker's table."""
    receipt = json.loads((folder / "receipt.json").read_bytes())
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    assert body.stores == [0, 1] and body.receiver is None and body.revision is None
    module = nodes[nodes[root]["first"]]
    scan = nodes[module["next"]]
    names = [n for n in nodes.values() if n["kind"] == 17]
    store, = (n for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 22)
    element = nodes[store["left"]]
    value = nodes[store["right"]]
    reject_ir(ir, root, [
        (store, "integer", 26), (store, "symbol", 0), (element, "type_id", 5), (element, "third", 0),
        (value, "type_id", 5), (nodes[element["right"]], "type_id", 1),
        *((n, "symbol", scan["symbol"]) for n in names if n["symbol"] == module["symbol"]),
        *((n, "symbol", module["symbol"]) for n in names if n["symbol"] == scan["symbol"]),
    ])
    evidence = json.loads((folder / "capture.json").read_bytes())
    kernel.stored_fields(evidence)
    for key, wrong in (("integer", 26), ("symbol", 0)):
        changed = copy.deepcopy(evidence)
        next(n for n in changed["nodes"] if n["id"] == store["id"])[key] = wrong
        reject("exclusive record", lambda: kernel.stored_fields(changed))
    # A record that is not written keeps its bytes as one view.
    entry = evidence["functions"][0]["projected"]
    reject("unsupported table", lambda: kernel.projected_fields(evidence, entry, set()))
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    reject_wasm(folder, receipt, [
        ("mask another width", "200341ff0171", "200341fe0171"), ("test another flag", "41ee006a", "41ed006a"),
        ("lose the full test", "88520d00", "88510d00"), ("clear overflow", "210541012106", "210541002106"),
        ("shift by five", "42048642", "42058642"), ("add another tag", "4208", "4209"),
        ("lose the increment", "42017c21072005", "42007c21072005"), ("store the index", "20043a0000", "20053a0000"),
        ("read another table", "2000419d06", "2001419d06"),
    ], "run")


def examples():
    """The array readers of mark and finish keep the address resolver out of line, so those proofs cover its return."""
    root = Path(__file__).resolve().parents[1]
    source = root / "examples/several_records"
    output = subprocess.check_output(
        [root / "gooxedo", "batch", source / "records.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([root / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    cases = {
        "mark": [("write the log twice", "2001101421", "2000101421"), ("store another value", "42032103", "42042103")],
        "finish": [("lose the early return", "0c010b", "0c000b"), ("read another field", "41086a", "41006a"),
                   ("write the log on return", "2001101421032003101420043703000c", "2000101421032003101420043703000c")],
        "choose": [("skip the flagged case", "450d00200010", "450d01200010"),
                   ("write the wrong column", "6a41016a21", "6a41006a21"), ("store another value", "42022104", "42032104")],
        "clear": [("store one", "410021042003", "410121042003"), ("store the address", "20043a0000", "20033a0000")],
        "fill": [("store another byte", "41ff0121", "41fe0121"), ("write the index twice", "2000101421032002", "2003101421032002")],
        "copy": [("read the written array", "2002101428020010142205", "2001101428020010142205"),
                 ("store the address", "20053a0000", "20043a0000")],
    }
    backend = ("choose", "clear", "fill", "copy")
    for row in json.loads(module.read_bytes())["functions"]:
        folder = module.parent / f"function-{row['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        if receipt["function"] in cases:
            assert receipt["signature"]["stores"] == [0, 1]
            assert receipt["function"] in backend or "W.ReturnOne{}" in (folder / "Target.bend").read_text()
            if receipt["function"] in backend:
                subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
            reject_wasm(folder, receipt, cases[receipt["function"]],
                        "Target.execution" if receipt["function"] in backend else "execution")


def translated(folder):
    """The model from the extractor must equal the captured tree. This needs no user laws."""
    verify = (folder / "Verify.bend").read_text()
    law = verify[verify.index("law translation:"):verify.index("def translation(")]
    head = verify[len(law) + verify.index("law translation:"):].partition("\n")[0]
    imports = "".join(f"import ./{name}.bend as {alias}\n" for name, alias in
                      (("Semantics", "S"), ("Goose", "G"), ("Capture", "C"), ("Model", "Model")))
    (folder / "Translation.bend").write_text(f"import Base\n{imports}\n{law}{head}\n  {{==}}\n")
    run = subprocess.run(["bend", "Translation.bend", "--check-only"], cwd=folder, capture_output=True, text=True)
    assert run.returncode == 0 and "ALL PROOFS CHECK" in run.stdout, run.stdout + run.stderr


def unsupported(work, compiler):
    """These sources type-check, but their records cannot be told apart or are not both returned."""
    bad = work / "stores.goose"
    bad.write_text("""struct Log { last: i64, full: bool }
struct State { current: i64, extra: i64 }
struct Row { on: bool, value: i64 }
struct Rows { rows: Row[:], used: i64 }
fn same(a: State&, b: State&) { a.current = 1; b.current = 2; }
fn put(log: Log&, state: State&) { log.last = 1; state.current = 2; }
fn inner(log: Log&, state: State&, c: bool) { if c { let x = log.last; log.last = 3; state.current = x; } }
fn once(log: Log&, state: State&, c: bool) { if c { let x = state.extra; state.current = x; } log.last = 1; }
fn stops(log: Log&, state: State&, c: bool) { if c { let x = log.last; state.current = x; return; } log.last = 4; }
fn compound(log: Log&, state: State&) { log.last += 1; state.current -= 2; }
fn merge(t: Rows&, i: i64, m: i64) { t.rows[i].value |= m; }
fn otherwise(log: Log&, state: State&, a: bool, b: bool) { if a { log.last = 1; } else if b { state.current = 2; } log.full = b; }
fn column(log: Log&, t: Rows&, i: i64) { if t.rows[i].on { log.last = 1; } t.used = 2; }
fn copied(log: Log&, t: Rows&, old: const Rows&) { log.last = old.used; t.used = 1; }
fn has(s: const u8[:], k: u8) -> bool { for b in s { if b == k { return true; } } return false; }
fn spaces(s: const u8[:]) -> i64 { var i = 0; while i < s.len && s[i] == ' ' { i++; } return i; }
fn asks(log: Log&, state: State&, s: const u8[:], k: u8) { log.full = has(s, k); state.current = 2; }
fn scans(log: Log&, state: State&, s: const u8[:]) { log.last = spaces(s); state.current = 2; }
fn incr(state: State&) { state.current += 1; }
fn helps(log: Log&, state: State&) { incr(state); log.last = 1; }
struct Queue { items: i64[:], used: i64 }
struct Small { items: i32[:], used: i64 }
fn queue(log: Log&, q: Queue&, x: i64) { q.items[q.used] = x; q.used++; log.last = x; }
fn narrow(log: Log&, q: Small&, i: i32, x: i32) { q.items[i] = x; log.last++; }
fn put1(q: Queue&, x: i64) { q.items[q.used] = x; q.used++; }
fn via(log: Log&, q: Queue&, x: i64) { put1(q, x); log.last = x; }
fn nudge(state: State&) { incr(state); }
fn deep(log: Log&, state: State&) { nudge(state); log.last = 1; }
fn alone(q: Queue&, x: i64) { q.items[q.used] = x; q.used++; }
fn add(log: Log&, q: Queue&, x: i64) { q.items[0] += x; log.last = x; }
fn nested(log: Log&, state: State&) { put(log,state); }
fn looped(log: Log&, state: State&) { for i in 0..3 { log.last = i; } state.current = 2; }
struct Memo { bytes: u8[>..]&, used: i64 }
fn mark(m: Memo&, i: i64, v: u8) { m.bytes[i] = v; }
fn marks(log: Log&, m: Memo&, i: i64, v: u8) { mark(m, i, v); log.last = i; }
fn known(log: Log&, m: Memo&, i: i64, v: u8) { if m.bytes[i] == 0 { m.bytes[i] = v; } log.last = i; }
fn local(log: Log&, state: State&) { var x = 1; x = 2; log.last = x; state.current = x; }
""")
    raw = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad])
    ir = json.loads(raw)
    def root(name):
        node, = [n for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name]
        return node["id"]
    # Goals run both the projection and the extractor. No laws are needed.
    cli = Path(__file__).resolve().parents[1] / "gooxedo"
    for name in ("put", "inner", "once", "stops", "compound", "merge", "otherwise", "column", "asks", "scans", "helps",
                 "queue", "narrow", "via", "deep", "marks"):
        body = capture.capture_root(ir, root(name))
        assert body.stores == ([0, 1] if name != "merge" else [])
        evidence = body.evidence
        goals = subprocess.check_output([cli, "goals", bad, name, "--wasm", "-O2"], stderr=subprocess.DEVNULL, text=True)
        # A loop needs an induction from the user's proof.
        if name not in ("asks", "scans"):
            translated(Path(goals.strip()))
        if name == "merge":
            kernel.projected_fields(evidence, body.projected)
        else:
            changed = kernel.stored_fields(evidence)
            for record in (body.projected, *body.projected["others"]):
                kernel.projected_fields(evidence, record, changed)
    # A condition can name a byte of the stored array.
    rule = work / "marks.json"
    rule.write_text(json.dumps([{"function": "marks", "requires": ["==", ["cell", ["field", "m", "bytes"], "i", "value"], 0]}]))
    subprocess.run([cli, "goals", bad, "marks", "--wasm", "-O2", "--contracts", rule], check=True, stdout=subprocess.DEVNULL)
    run = subprocess.run([cli, "model", bad, "known"], capture_output=True, text=True)
    assert run.returncode == 1 and "expected a byte table that is only stored" in run.stderr, run.stderr
    # Capture refuses a loop around a write. The kernel must not rely on
    # that, also for a function that writes only through another one.
    evidence = capture.capture_root(ir, root("deep")).evidence
    blocks = [i for i, n in enumerate(evidence["nodes"]) if n["kind"] == 11]
    assert len(blocks) == 3
    for i in blocks:
        for kind in (28, 29, 30):
            changed = copy.deepcopy(evidence)
            changed["nodes"][i]["kind"] = kind
            reject("unsupported loop", lambda: kernel.stored_fields(changed))
    # The statement rule passes both exclusive fields through the callee.
    # Check the callee's two return projections as well as the offsets
    # of the two records in the joined receiver.
    nested = capture.capture_root(ir, root("nested"))
    caller, callee = nested.evidence["functions"]
    assert (caller["function"], callee["function"]) == ("nested", "put")
    assert caller["emission"]["calls"] == [{"function": 1, "kind": "whole", "fields": [0, 2]}]
    for entry in (caller, callee):
        assert capture.joined_records(entry) == [0, 1]
        assert kernel.joined_records(entry) == [(0, 0, 0), (1, 2, 9)]
    goals = subprocess.check_output([cli, "goals", bad, "nested", "--wasm", "-O2"], stderr=subprocess.DEVNULL, text=True)
    translated(Path(goals.strip()))
    for name, why in (("same", "expected one writable record"), ("copied", "expected one writable record"),
                      ("looped", "expected an earlier loop over a table length"), ("alone", "element store beside another"),
                      ("add", "column assignment"), ("known", "byte table that is only stored")):
        reject(why, lambda: capture.capture_root(ir, root(name)))
    # A changed local variable needs the general statement rule. It joins the two records.
    joined = capture.capture_root(ir, root("local")).evidence["functions"][0]["emission"]["joined"]
    assert joined == [0, 1], joined
    print("rejected unsupported writes to several records")
