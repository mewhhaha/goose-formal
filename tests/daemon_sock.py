"""Check the packed argument table and the borrowed result of driver_daemon_sock."""
import copy
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from record_positions import reject, reject_legacy_slice
from step_entries import rows
from tools import extractor
from trusted import capture, contracts, kernel

ROOT = Path(__file__).resolve().parents[1]
MASK = (1 << 64) - 1


def readers(goosew):
    program = """
struct Options { index: i64 }
fn main() {}
fn pick(args: u8[:][:], o: const Options&) -> const u8[:] {
    return args[o.index];
}
fn trim(args: u8[:][:], o: const Options&) -> const u8[:] {
    let v = args[o.index];
    return v[2..];
}
fn reversed(o: const Options&, args: u8[:][:]) -> const u8[:] {
    return args[o.index];
}
fn alone(args: u8[:][:]) -> const u8[:] {
    return args[0];
}
fn update(args: u8[:][:], o: Options&) -> const u8[:] {
    o.index = 0;
    return args[o.index];
}
fn extra(args: u8[:][:], o: const Options&, i: i64) -> const u8[:] {
    return args[i];
}
fn integers(args: i64[:][:], o: const Options&) -> const i64[:] {
    return args[o.index];
}
"""
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "texts.goose"
        source.write_text(program)
        raw = subprocess.check_output([goosew, "--no-daemon", "--library", "-O2", "--check", "--dump-ir", source])
    ir = json.loads(raw)
    lookup = capture.Selector(ir)
    for name in ("pick", "trim", "reversed", "alone", "update", "extra", "integers"):
        root = lookup.select(name)["id"]
        allowed = name in ("pick", "trim")
        result = subprocess.run([*extractor.command(len(raw)), name, str(root)], input=raw, capture_output=True)
        assert result.returncode == (0 if allowed else 1), (name, result.stderr)
        try:
            cap = capture.capture_root(ir, root)
        except ValueError as exc:
            assert not allowed, (name, exc)
        else:
            assert allowed and len(cap.text_slices) == 1
            body = cap.modules()["Capture.bend"]
            assert "G.AsSlice{G.Index{G.Name{0n}" in body
            assert b"S.as_slice(S.apply(~S.index, v0," in result.stdout
            assert ("G.Slice{" in body) == (b"S.subview" in result.stdout) == (name == "trim")
    args = {"xs": ("views", 0), "k": ("i32", 1), "flag": ("bit", 2), "bytes": ("bytes", 3)}
    assert contracts.condition(["view", "xs", "k"], args) == (
        "bytes", ("G.AsSlice", ("G.Index", ("G.Name", 0), ("G.Widen32", ("G.Name", 1)))))
    for expr in (["view", "xs", "flag"], ["view", "bytes", 0], ["byte", "xs", 0]):
        try:
            contracts.condition(expr, args)
        except ValueError:
            continue
        raise AssertionError(f"accepted a view with the wrong argument types: {expr}")
    print("Both readers accepted two byte-slice tables and rejected five unsupported forms")


def sources(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == ""
    nodes = ir["nodes"]
    outer, record = original.evidence["functions"][0]["params"]
    table = ir["types"][outer]
    text = ir["types"][table["element"]]
    index, = (n for n in nodes.values() if n["kind"] == 22)
    view, = (n for n in nodes.values() if n["kind"] == 23)
    raw = nodes[view["left"]]
    start = nodes[view["right"]]
    assert start["integer"] == 14 and index["type_id"] == view["type_id"] == text["id"]
    reject_ir(ir, root, [
        (ir["types"][record], "flags", 0), (table, "element", 6), (text, "element", 5),
        *((t, k, v) for t in (table, text) for k, v in
          (("size", 16), ("flags", 4), ("array_kind", 1), ("count", 1), ("storage", 1),
           ("tail", 0), ("length_storage", 0))),
        *((n, k, v) for n in (index, view) for k, v in
          (("type_id", 5), ("third", n["right"]), ("symbol", raw["symbol"]), ("integer", 1),
           ("captures", root), ("coerced_type", 5))),
        (nodes[index["left"]], "symbol", raw["symbol"]), (raw, "type_id", outer),
        (nodes[index["right"]], "type_id", 4), (start, "type_id", 4), (start, "integer", 13),
    ])
    block = nodes[nodes[root]["right"]]
    binding = nodes[nodes[block["first"]]["next"]]
    conditional = nodes[binding["next"]]
    trimmed = nodes[nodes[conditional["right"]]["first"]]
    reject_stale_source(folder, ir, root, original, [
        (block, "first", binding["id"]), (binding, "next", conditional["next"]),
        (trimmed, "first", view["left"]),
    ], reading="")


def borrows(folder, receipt, book):
    replay = runpy.run_path(str(ROOT / "gooxedo"))
    reject_legacy_slice(receipt, replay["audit_archive"])
    verify = replay["audit_result_scope"]
    captured = capture.replay_rows(folder)
    verify(receipt, captured)
    assumptions = receipt["assumptions"]
    line, = (s for s in assumptions if s.startswith("The byte-slice table consists of"))
    removed = [s for s in assumptions if s != line]
    reject("byte-slice table assumptions mismatch", lambda: verify({**receipt, "assumptions": removed}, captured))
    signature, target, name = receipt["signature"], receipt["wasm"], receipt["function"]
    archived = json.loads((folder / "capture.json").read_bytes())
    kernel.audit_inputs(book, signature, archived, name, target)
    (outer, inner), = signature["text_slices"]
    for table in ([], [[inner, outer]], [[outer, 6]]):
        altered = {**signature, "text_slices": table}
        reject("slice signature mismatch", lambda: kernel.audit_inputs(book, altered, archived, name, target))
    for ident in (outer, inner):
        changed = copy.deepcopy(archived)
        declared, = (t for t in changed["components"] if t["id"] == ident)
        declared["size"] = 16
        reject("invalid packed byte slice layout", lambda: kernel.audit_inputs(book, signature, changed, name, target))


def sem(label, *args):
    return wrap("Semantics_3a_" + label, *args)


def slice_sources(book):
    """Only an indexed row has an address in front of its payload."""
    def expr(label, *args):
        return wrap("Goose_3a_" + label, *args)

    name = expr("Name", 0)
    index = expr("Index", name, expr("Integer", 0))
    data = rows(91, 17, 88)
    for source, value, expected in (
        (index, sem("Table", rows(data)), sem("Good", sem("View", 0, 2, rows(17, 88)))),
        (name, sem("Buffer", rows(91), rows(17, 88)), sem("Good", sem("View", 0, 3, data))),
        (name, sem("Row", data), sem("Fault")),
    ):
        env = expr("Bind", 0, sem("Good", value), expr("EmptyEnv"))
        got = book.invoke("Goose_3a_execute", (expr("AsSlice", source), env, sem("Exact")))
        assert book.quote(got) == book.quote(expected), source


def cases(book):
    previous = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    count = 0
    try:
        sys.setrecursionlimit(max(previous, 20_000))
        slice_sources(book)
        for index, data in [(-1, []), (0, []), (0, [[]]), (0, [[123]]), (1, [[123]]),
                            (-(1 << 63), [[]]), ((1 << 63) - 1, [[]]), (1 << 32, [[123]]),
                            *((1, [[17, 7], [47, *range(n)], [47, 0]]) for n in (1, 13, 14, 15, 33))]:
            for trim in (False, True):
                args = (index & MASK, wrap(str(trim)), rows(*(rows(*r) for r in data)))
                skip = 14 if trim else 0
                result = sem("Fault")
                if index < 0:
                    result = sem("Good", sem("View", 0, 0, rows()))
                elif index < len(data) and skip <= len(data[index][1:]):
                    payload = data[index][1:]
                    result = sem("Good", sem("View", skip, len(payload) - skip, rows(*payload)))
                allowed = sem("Good", sem("Bit", wrap(str(result != sem("Fault")))))
                for root, expected in (("Requires_3a_entry", allowed), ("Capture_3a_tree", result)):
                    book.fuel, book.nodes = fuel, nodes
                    env = book.invoke("Capture_3a_inputs", args)
                    got = book.invoke("Goose_3a_eval", (book.invoke(root, ()), env, sem("Exact")))
                    assert book.quote(got) == book.quote(expected), (count, root)
                count += 1
    finally:
        sys.setrecursionlimit(previous)
    print("Checked", count, "byte-slice entries and results")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "execution", "certified"} <= receipt["checks"].keys()
    assert set(receipt["claims"]) == {"post"}
    sources(folder)
    book = (folder / "Proof.bendtt").read_text()
    borrows(folder, receipt, book)
    cases(ClosedBook(book))
    reject_wasm(folder, receipt, [
        ("negative index", "4200590d00", "4200550d00"),
        ("outer bound", "4220885a0440", "422088560440"),
        ("header stride", "a74103746a", "a74102746a"),
        ("flag offset", "41d9016a4101", "41d8016a4101"),
        ("suffix start", "420e2105", "420d2105"),
        ("inner bound", "20052006560440", "200520065a0440"),
        ("suffix length", "200620057d4220", "200620057c4220"),
    ])
