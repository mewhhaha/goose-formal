"""Exercise the rebuild and the extension of the type index and reject changed bodies."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel
from trusted.capture import capture_root

TESTS = Path(__file__).resolve().parent


def source(folder):
    ir, root, body = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    tree = body.modules()["Capture.bend"]

    def below(i):
        while i in nodes:
            yield nodes[i]
            for k in ("left", "right", "first"):
                yield from below(nodes[i][k])
            i = nodes[i]["next"]

    own = list(below(nodes[root]["right"]))
    double, scan = (n for n in own if n["kind"] == 28)
    fill, = (n for n in own if n["kind"] == 29)
    size, row_id = (n for n in own if n["kind"] == 10)
    calls = {}
    for n in own:
        if n["kind"] == 20:
            calls.setdefault(tokens[n["token"]]["text"], []).append(n)
    clear, = calls["clear"]
    resize, = calls["resize"]
    push, = calls["push"]
    first, second = calls["type_link"]
    shift, step = (n for n in own if n["kind"] == 36)
    bounds, old = nodes[fill["left"]], nodes[fill["right"]]
    test = nodes[scan["left"]]
    indexed, types = nodes[test["left"]], nodes[test["right"]]

    def argument(call, k):
        n = nodes[call["left"]]
        for _ in range(k):
            n = nodes[n["next"]]
        return n

    other = argument(push, 1)["symbol"]
    reject_ir(ir, root, [
        # The size is a mutable i64 local, the row number a constant one.
        (size, "flags", 256), (size, "type_id", 4), (row_id, "type_id", 4),
        # Both loops and the range keep their form.
        (double, "kind", 27), (scan, "kind", 27), (bounds, "integer", 53), (nodes[bounds["left"]], "integer", 1),
        (shift, "integer", 38), (shift, "left", indexed["id"]), (step, "integer", 27),
        (nodes[double["left"]], "integer", 41), (test, "integer", 41),
        # The table is cleared before it is enlarged, and only that one.
        (clear, "next", resize["next"]), (argument(clear, 1), "symbol", other), (argument(resize, 1), "symbol", other),
        (clear, "next", fill["id"]),
        # The two linked tables and the counter are the ones of the record.
        (argument(push, 1), "symbol", argument(clear, 1)["symbol"]), (nodes[step["left"]], "symbol", other),
        (argument(first, 2), "symbol", row_id["symbol"]), (argument(second, 2), "symbol", size["symbol"]),
        (argument(first, 1), "symbol", size["symbol"]),
    ])

    # Another number or order of effects is a legal program with another tree.
    def another(change, *keys):
        prior = [n[k] for n, k in keys]
        change()
        assert capture_root(ir, root).modules()["Capture.bend"] != tree
        for (n, k), value in zip(keys, prior):
            n[k] = value

    literals = [n for n in own if n["kind"] == 12]
    for n in literals:
        another(lambda: n.update(integer=n["integer"] + 1), (n, "integer"))
    assert capture_root(ir, root).modules()["Capture.bend"] == tree
    print("Distinguished", len(literals), "changed numbers in the source")


def signature(folder, receipt):
    """The kernel derives the roles of the tables again from the archived rows."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        target = json.loads(json.dumps(receipt["wasm"]))
        if change:
            change(cap["functions"][0], sig)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], target)

    def role(**changes):
        def change(function, sig):
            function["rebuild"] = sig["rebuild"] = {**sig["rebuild"], **changes}
        return change

    def table(function, name):
        entry, = (f["table"] for f in function["projected"]["observed"] if f["name"] == name)
        return entry

    audit()
    changes = [
        ("no roles", lambda f, s: (f.pop("rebuild"), s.pop("rebuild"))),
        ("roles missing from the receipt", lambda f, s: s.pop("rebuild")),
        ("roles missing from the capture", lambda f, s: f.pop("rebuild")),
        ("exchanged tables", role(table=17, rows=16)), ("exchanged extent", role(extent=16, table=5)),
        ("rebuilt extent", role(table=5)), ("another counter", role(count=19)), ("Boolean counter", role(count=True)),
        ("an unknown role", role(spare=1)), ("a list update", lambda f, s: f.update(rewrites=[16, 17])),
        ("another loop bound", lambda f, s: f["extent"].update(field=16)),
        ("no loop bound", lambda f, s: f.pop("extent")),
        ("buckets that are not cleared", lambda f, s: table(f, "type_buckets").pop("clear")),
        ("buckets that never grow", lambda f, s: table(f, "type_buckets").pop("refill")),
        ("read-only buckets", lambda f, s: table(f, "type_buckets").pop("revise")),
        ("links without new rows", lambda f, s: table(f, "type_links").pop("append")),
        ("read-only links", lambda f, s: table(f, "type_links").pop("revise")),
        ("written types", lambda f, s: table(f, "types").update(revise=True)),
        ("wrong stride", lambda f, s: table(f, "type_links").update(stride=24)),
        ("a result", lambda f, s: f.update(results=[5])),
    ]
    for label, change in changes:
        try:
            audit(change)
        except (KeyError, ValueError, IndexError):
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the rebuilt tables")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    source(folder)
    signature(folder, receipt)
    subprocess.run(["node", TESTS / "type_index.mjs", folder], check=True)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
