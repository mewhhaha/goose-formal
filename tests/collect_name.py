"""The name collector dispatches the dependency update and a separately proved fact probe."""
import copy
import json
from pathlib import Path

from changes import reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from trusted import capture, kernel


def source(folder):
    evidence = json.loads((folder / "capture.json").read_bytes())
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {k: {n["id"]: n for n in rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    known = {key: general for key, general, _ in evidence["known"]}

    def read():
        return capture.capture_root(ir, evidence["root"], known=known)

    original = read()
    assert json.loads(json.dumps(original.evidence)) == evidence
    nodes = ir["nodes"]
    fns = evidence["functions"]
    assert capture.vector_caller(fns, nodes)
    # The call takes the collector, symbol, mask and zero call increment.
    fact, = known
    call, = (n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == nodes[fact]["symbol"])
    receiver = nodes[call["first"]]
    symbol = nodes[receiver["next"]]
    mask = nodes[symbol["next"]]
    increment = nodes[mask["next"]]
    assert mask["integer"] == 50 and increment["integer"] == 0
    for target, key, wrong in ((mask, "integer", 49), (mask, "type_id", 5), (increment, "integer", 1),
                               (symbol, "type_id", 5), (receiver, "next", mask["id"])):
        old = target[key]
        assert old != wrong
        target[key] = wrong
        try:
            changed = read()
        except ValueError:
            pass
        else:
            assert changed.modules()["Capture.bend"] != original.modules()["Capture.bend"], (key, wrong)
        target[key] = old

    # A probe must neither borrow the disjoint map nor change the
    # dependency slice behind its caller.
    fields = {f["name"]: f["ordinal"] for f in fns[-1]["projected"]["observed"]}
    for name in ("fn_to_idx", "dep_edges"):
        bad = copy.deepcopy(fns)
        bad[-1]["known"]["keys"][0][1].append(fields[name])
        bad[0]["emission"]["calls"][1]["fields"].append(fields[name])
        assert not capture.vector_caller(bad, nodes)
    # Keep the same set of borrowed fields but index the shared table
    # instead of taking its length. The dependency writer must refuse it.
    slot = fns[-1]["projected"]["fields"][fields["slots"]]
    changed = copy.deepcopy(nodes)
    for n in changed.values():
        if n["kind"] == 20 and n["first"] in nodes and nodes[n["first"]]["symbol"] == slot:
            n.update(kind=22, left=n["first"], right=increment["id"], first=-1, type_id=4)
    assert not capture.vector_caller(fns, changed)
    print("Distinguished changed arguments and rejected changed fields and indexed slot reads")


def retained(folder):
    """Only a row of a disjoint immutable slice survives a change of part."""
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    book.fuel = 1_000_000

    def w(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    missing = w("Unknown")
    cols = w("Column", 4, 0, w("Dword"), missing)
    rows = wrap("Con", wrap("Con", 41, wrap("Nil")), wrap("Nil"))
    state = w("Editing", w("Saved"), missing)
    for layout in (cols, w("SliceAt", 11, cols), w("ReadOnly", cols)):
        addr = book.invoke("Wasm_3a_match__address", (state, 96, 8, layout, rows, 0))
        slot = book.invoke("Wasm_3a_opened__slot", (addr, missing, missing))
        if book.quote(layout) == book.quote(w("ReadOnly", cols)):
            assert book.quote(slot) == book.quote(addr)
            value = book.invoke("Wasm_3a_load32", (4, slot, state))
            assert book.quote(value) == book.quote(w("Full32", 41))
        else:
            assert book.quote(slot) == book.quote(missing)
    print("Retained only the row of the disjoint immutable slice")


def check(folder):
    source(folder)
    retained(folder)
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["known"] == ["opt_collect_fact"] and "calls" in receipt["checks"]
    examples = Path(__file__).resolve().parents[1] / "examples"
    actual = json.loads((folder / "contracts.json").read_bytes())
    owner = json.loads((examples / "step_writers/opt_collect_name_owner.json").read_bytes())
    fact = json.loads((examples / "optimizer/collect-fact/conditions.json").read_bytes())
    assert actual[1:] == owner + fact
    for part in ("stack", "offsets", "rows"):
        target = copy.deepcopy(receipt["wasm"])
        needs, = (f["known"] for f in target["callees"] if "known" in f)
        if part == "stack":
            needs[part] += 1
        else:
            needs[part][0] += 1
        try:
            kernel.audit(folder, target, receipt["signature"], receipt["function"], receipt["contracts"], pin=True)
        except ValueError as exc:
            expected = "stand-in for a function" if part == "stack" else "lends other fields"
            assert expected in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed probe {part}")
    reject_wasm(folder, receipt, [
        ("halve the node stride", "a74106746a2105", "a74105746a2105"),
        ("test a different move flag", "428080808080808004834200", "428080808080808002834200"),
        ("pass a negative symbol", "4100480d0020012005", "41004e0d0020012005"),
        ("leave out a fact flag", "4103410010bd0d", "4101410010bd0d"),
        ("increase the call count", "4103410010bd0d", "4103410110bd0d"),
    ], "BACKEND.ran")
