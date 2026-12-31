"""Module variables that a function reads and writes, and wrong addresses for them."""
import copy
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel, linkage, places, wasm
from trusted.capture import Selector, holds_variables, limited_queries
from trusted.layout import audit_layout, layout

SOURCE = """struct Row { key: i32, size: i64 }
root struct Box { items: i32[>..], n: i64 }
let size: i64[3] = [1, 2, 3];
var numbers: i32[>..] = [];
var rows: Row[>..] = [];
var others: i32[>..] = [];
var total: i64 = 3;
var last: i64 = 0;
var on: bool = true;
var box: Box;
struct Node { left: i64, right: i64, kind: i32 }
var nodes: Node[>..] = [];
struct Line { tok: i32, line: i32, sid: i32 }
var lines: Line[>..] = [];

export fn setter(i: i64) { total = i; }
export fn turn(b: bool) { on = b; }
export fn counter(k: i64) -> i64 { total = total + k; return total; }
export fn bump(k: i64) { if total < 100 { total = total + 1; } }
recursive fn leaf(i: i64) -> i64 { if i < 0 || i >= others.len { return 0; } return others[i] as i64; }
export fn caller(i: i64) -> i64 { return leaf(i) & 7; }
export fn row(i: i64) -> i64 { if i < 0 || i >= rows.len { return 0; } let r: const Row& = rows[i]; return r.size + (r.key as i64); }
fn setter_of(v: i64) { total = v; }
export fn through(v: i64) { setter_of(v); last = v; }
recursive fn beside(b: Box&, i: i64) -> i64 { if i < 0 || i >= numbers.len { return 0; } b.n = i; return numbers[i] as i64; }
recursive fn pick(xs: const i32[>..]&, i: i64) -> i64 {
    if i < 0 || i >= xs.len || i >= numbers.len { return 0; }
    return (xs[i] as i64) + (numbers[i] as i64);
}
export fn aliased() { put(numbers, 0); }
recursive fn put(xs: i32[>..]&, i: i64) { if i < 0 || i >= xs.len || i >= numbers.len { return; } xs[i] = 5; numbers[i] = 6; }
recursive fn peek(xs: const i32[>..]&, i: i64) { if i < 0 || i >= xs.len || i >= numbers.len { return; } numbers[i] = 6; others.push(xs[i]); }
recursive fn both(b: Box&, i: i64) { if i >= 0 && i < numbers.len { b.n = i; numbers[i] = 1; } }
export fn use(i: i64) -> i64 { both(box, i); peek(numbers, i); return beside(box, i) + pick(others, i); }
recursive fn clear_tables() { numbers.clear(); others.clear(); }
export fn clean() { clear_tables(); last = 0; }
recursive fn increment(a: i64) -> i64 { return a + 1; }
export fn ordinary(a: i64) -> i64 { return increment(a) + 1; }
recursive fn query(node: i64) -> bool {
    if node < 0 { return false; }
    let n: const Node& = nodes[node];
    if n.kind == 1 { return query(n.left) && query(n.right); }
    return n.kind == 2;
}
export fn search(node: i64) -> bool { return query(node) || query(nodes[node].left); }
export fn note(tok: i32, line: i32, sid: i32) {
    for entry in lines { if entry.tok == tok { return; } }
    lines.push(Line { tok: tok, line: line, sid: sid });
}
fn main() { }
"""
# The variables that each function uses. The first address is 1024. The array
# size takes 24 bytes, so numbers is at 24, rows at 48, others at 72 and total at 96.
READ = {
    "setter": {"total": 96}, "turn": {"on": 112}, "counter": {"total": 96}, "bump": {"total": 96},
    "leaf": {"others": 72}, "caller": {"others": 72}, "row": {"rows": 48}, "through": {"total": 96, "last": 104},
    "beside": {"numbers": 24}, "pick": {"numbers": 24},
}
WRITTEN = {"setter", "turn", "counter", "bump", "through"}
# A variable could be reached in two ways, or two records are written.
REFUSED = ("aliased", "put", "peek", "both")


def refused(action, *args):
    try:
        action(*args)
    except ValueError as error:
        return str(error)
    raise AssertionError("accepted a wrong module variable")


def forged_evidence(evidence):
    """Wrong places for the variables in the evidence of one function."""
    kernel.audit_variables(evidence, evidence["functions"][0]["projected"])

    def change(edit):
        copied = copy.deepcopy(evidence)
        edit(copied["functions"][0]["projected"])
        refused(kernel.audit_variables, copied, copied["functions"][0]["projected"])

    change(lambda r: r["frame_offsets"].reverse())
    change(lambda r: r["frame_offsets"].__setitem__(1, r["frame_offsets"][0]))
    change(lambda r: r["frame_offsets"].__setitem__(0, None))
    change(lambda r: r["sizes"].__setitem__(0, r["sizes"][0] + 1 << 10))
    change(lambda r: r["observed"][0].update(offset=r["frame_offsets"][0]))
    change(lambda r: r.update(bytes=r["bytes"] + 8))


def call_arities(ir, binary, indices, data, path, level):
    """Module variables cost no arguments, including beside an explicit argument."""
    cases = [("clean", "clear_tables", 0), ("caller", "leaf", 1), ("ordinary", "increment", 1)]
    if not level:  # At -O2 the setter is inlined.
        cases.append(("through", "setter_of", 1))
    lookup = Selector(ir)
    for name, called, count in cases:
        captured = lookup.read(name, None, 0)
        target = wasm.decode(ir, captured, path, indices, binary).metadata
        audit_layout(data, target, captured.evidence["functions"])
        callees = {c["function_index"]: c for c in target["callees"]}
        i, = (i for i, c in callees.items() if c["name"] == called)
        assert target["calls"].count([i, count]) == 1
        assert len(binary.body(i)[1][0]) == count
        kernel.audit_call_arities(data, target, callees)
        for wrong in ({0, 1, 2} - {count}):
            calls = [[k, wrong if k == i else n] for k, n in target["calls"]]
            assert "wrong arity" in refused(kernel.audit_call_arities, data, dict(target, calls=calls), callees)

    # Each entry to the query has two recursive leaves. Their receiver
    # is the synthetic module record, so the binary takes only the node.
    search = lookup.read("search")
    query, = limited_queries(search.evidence["functions"])
    assert holds_variables(query) and len(query["deep"]["targets"]) == 2
    assert len(binary.body(indices[query["root"]])[1][0]) == 1
    assert "explicit receiver for a recursive query" in refused(wasm.decode, ir, search, path, indices, binary)


def table_scan(cli, path, level):
    """The first local is the key, even though the loop scans a module variable."""
    request = SimpleNamespace(function="note", params=None, returns=None, assumes=None, general=False,
                              partial=False, known=(), module=None)
    (model, captured, (target, data), record), = cli.extract_many(path, [request], level)
    assert captured.reading == "$=" and b"S.word32(p1), S.word32(p2), S.word32(p3)" in model
    meta = target.metadata
    assert len(layout(data).body(meta["function_index"])[1][0]) == 3
    assert meta["procedure"]["rows"] == [[176, 1]]
    execution = target.modules(captured, True, False)[0]
    assert "W.module_record(inputs(p0, p1, p2, p3, record, data0))" in execution
    assert "W.Trip{1n+S.rows(p0)," in execution

    signature = copy.deepcopy(record["signature"])
    signature["emission"]["steps"] = False
    message = refused(kernel.procedure_call, "slots", 6, signature, meta, ("width", "trips", "callees"))
    assert "expected one written module record" in message


def bodies(cli, goosew, path, folder):
    """The addresses in the bodies of a whole module, and two variables that trade places."""
    for level in (0, 2):
        table_scan(cli, path, level)
        options, _, ir = cli.checked_ir(goosew, path, level)
        ir = json.loads(ir)
        wasm, stats = folder / f"{level}.wasm", folder / f"{level}.json"
        cli.run(goosew, *options, path, "--wasm-stats", stats, "-o", wasm)
        data = wasm.read_bytes()
        binary = layout(data)
        indices = cli.checked_indices(ir, binary, json.loads(stats.read_text()))
        call_arities(ir, binary, indices, data, path, level)
        arguments = ir, binary, indices, level
        linkage.check(*arguments)
        listed = places.areas(ir)
        at = next(i for i, entry in enumerate(listed) if ir["tokens"][ir["symbols"][entry[2]]["name_token"]]["text"] == "total")
        swapped = list(listed)
        swapped[at], swapped[at + 1] = (*listed[at][:2], listed[at + 1][2]), (*listed[at + 1][:2], listed[at][2])
        original, places.areas = places.areas, lambda _: swapped
        try:
            assert "the address of" in refused(linkage.check, *arguments)
        finally:
            places.areas = original


def machine():
    cases = "VariableCases.bend", "ClearCases.bend", "FitCases.bend", "CopyCases.bend"
    with tempfile.TemporaryDirectory() as folder:
        for file in [*(ROOT / "src").glob("*.bend"), *(ROOT / "tests" / name for name in cases)]:
            shutil.copy(file, folder)
        for name in cases:
            result = subprocess.run(["bend", name, "--check-only"], cwd=folder, capture_output=True, text=True)
            assert not result.returncode and "ALL PROOFS CHECK" in result.stdout, result.stdout + result.stderr


def check(goosew):
    cli = SimpleNamespace(**runpy.run_path(str(ROOT / "gooxedo")))
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        path = folder / "variables.goose"
        path.write_text(SOURCE)
        lookup = Selector(json.loads(cli.checked_ir(goosew, path, 2)[2]))
        requests = [SimpleNamespace(function=name, params=None, returns=None, assumes=None, general=False, partial=False, known=(), module=None)
                    for name in READ]
        # Both source readers and the reader of the compiled code.
        for request, (_, captured, _, _) in zip(requests, cli.extract_many(path, requests, 2), strict=True):
            name, record = request.function, captured.records[0]
            assert {f["name"]: f["offset"] for f in record["observed"]} == READ[name], name
            assert record["name"] == ("module&" if name in WRITTEN else "const module&"), name
        for name in REFUSED:
            refused(lookup.read, name, None, 0)
        forged_evidence(lookup.read("through", None, 0).evidence)
        bodies(cli, goosew, path, folder)
    machine()
    print(f"Read {len(READ)} functions with module variables, refused {len(REFUSED)}, and refused wrong addresses")


if __name__ == "__main__":
    check(os.environ.get("GOOSEW", "goosew"))
