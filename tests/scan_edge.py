"""Exercise a push beside a mutable slice in the two prescan edge writers."""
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


def chain(nodes, i):
    """Follow archived rows. The full tables are not stored in a receipt."""
    while i >= 0:
        yield nodes[i]
        i = nodes[i]["next"]


def push_call(ir):
    calls = [n for n in ir["nodes"].values()
             if n["kind"] == 20 and n["symbol"] >= 0 and ir["symbols"][n["symbol"]]["flags"] == 65]
    push, = calls
    return push


def source(folder, capture):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    assert body.slice_edit and body.revision == 9 and body.edit_append == (1 if capture else 3)
    push = push_call(ir)
    receiver, item = chain(nodes, push["first"])
    owner = nodes[receiver["left"]]
    outer = ir["types"][receiver["type_id"]]
    worker = next(n for n in nodes.values() if n["kind"] == 27 and n["third"] >= 0
                  and nodes[n["third"]]["first"] == push["id"])
    patch = nodes[nodes[worker["right"]]["first"]]
    tag = nodes[nodes[patch["first"]]["next"]]
    changes = [
        # Another destination, an immutable receiver or a second effect.
        (receiver, "symbol", nodes[worker["left"]]["symbol"]), (receiver, "type_id", 5),
        (outer, "flags", 4), (owner, "type_id", 5),
        (push, "symbol", patch["symbol"]), (push, "type_id", 0),
        # The worker test, the callee receiver and the patch tag.
        (nodes[worker["left"]], "type_id", 5),
        (nodes[patch["first"]], "symbol", nodes[tag["next"]]["symbol"]),
    ]
    if capture:
        first, second, *_ = chain(nodes, item["first"])
        changes += [(first, "symbol", second["symbol"]), (second, "type_id", 4), (item, "type_id", 5),
                    (nodes[first["right"]], "type_id", 4)]
    else:
        changes += [(item, "type_id", 5), (nodes[item["left"]], "symbol", owner["symbol"]),
                    (item, "flags", item["flags"] | 512)]
    reject_ir(ir, root, changes)
    # A different tag is a legal program. Its captured tree must differ.
    tree = body.modules()["Capture.bend"]
    tag["symbol"], prior = nodes[tag["next"]]["symbol"], tag["symbol"]
    assert capture_root(ir, root).modules()["Capture.bend"] != tree
    tag["symbol"] = prior
    assert capture_root(ir, root).modules()["Capture.bend"] == tree


def signature(folder, receipt, ordinal):
    """The kernel derives the append role again from the archived rows."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        target = json.loads(json.dumps(receipt["wasm"]))
        if change:
            change(cap["functions"], sig, target)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], target)

    def table(functions):
        return next(f["table"] for f in functions[0]["projected"]["observed"] if f["ordinal"] == ordinal)

    def name(value):
        def change(functions, sig, _):
            functions[0]["edit_append"] = sig["edit_append"] = value
        return change

    def omit(functions, sig, _):
        del functions[0]["edit_append"], sig["edit_append"]

    audit()
    changes = [
        ("omitted role", omit),
        ("role missing from the receipt", lambda f, s, t: s.pop("edit_append")),
        ("role missing from the capture", lambda f, s, t: f[0].pop("edit_append")),
        ("append to the slice", name(9)), ("append to another field", name(2)), ("Boolean role", name(True)),
        ("append in the callee", lambda f, s, t: f[1].update(edit_append=ordinal)),
        ("missing row reservation", lambda f, s, t: t.pop("reserved_row_bytes")),
        ("wrong row reservation", lambda f, s, t: t.update(reserved_row_bytes=t["reserved_row_bytes"] + 4)),
        ("missing append flag", lambda f, s, t: table(f).pop("append")),
        ("wrong stride", lambda f, s, t: table(f).update(stride=table(f)["stride"] + 4)),
        ("revised array", lambda f, s, t: table(f).update(revise=True)),
    ]
    for label, change in changes:
        try:
            audit(change)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the append role")


SMALL = """struct Patch { packed: i64 }
struct State { rows: Patch[:], own: Patch[>..]&, small: i32[>..]&, other: i32[>..]&, n: i64 }
fn append(s: State&, x: i64) { s.small.push(x as i32); }
"""
SHAPES = [
    ("s.rows[s.n].packed = x; s.small.push(x as i32);", "", None),
    ("s.rows[s.n].packed = x; append(s, x);", "", "expected a push to a separate table in the entry"),
    ("s.rows[s.n].packed = x; s.small.push(x as i32); s.other.push(x as i32);", "", "expected pushes to one table"),
    # The general rule reads these two, a store to a growing array beside the
    # push and a returned index.
    ("s.own[s.n].packed = x; s.small.push(x as i32);", "", None),
    ("let i = s.small.len; s.small.push(x as i32); return i;", " -> i64", None),
]


def shapes():
    """Capture only the combination of effects that the kernel can audit."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "shapes.goose"
        for body, result, reason in SHAPES:
            path.write_text(f"{SMALL}fn edit(s: State&, x: i64){result} {{ {body} }}\n")
            run = subprocess.run([TESTS.parent / "gooxedo", "model", "--library", path, "edit"],
                                 capture_output=True, text=True)
            if (run.returncode == 0) != (reason is None) or (reason and reason not in run.stderr):
                raise AssertionError(f"{body}: {run.stdout[-300:]}{run.stderr[-600:]}")
    print("Rejected", sum(reason is not None for _, _, reason in SHAPES), "unsupported pushes")


def mutations(folder, receipt, capture):
    # A wrong patch tag, destination field, value, stride, increment or
    # length. The first two pairs belong to the worker, the rest to the push.
    flag = ("wrong worker flag", "41ee006a", "41ec006a")
    if capture:
        cases = [
            flag, ("wrong patch tag", "420c842109", "420d842109"),
            ("wrong destination", "412b6a4104", "41306a4104"),
            ("wrong function field", "4181016a", "41dc006a"),
            ("target in the cursor", "41086a2105", "41106a2105"),
            ("lose the default cursor", "427f2109", "42002109"),
            ("wrong stride", "42182109", "42102109"),
            ("count two rows", "41016a2105", "41026a2105"),
        ]
    else:
        cases = [
            flag, ("wrong patch tag", "4207842108", "4206842108"),
            ("wrong destination", "41306a4104", "412b6a4104"),
            ("lose the symbol", "2001a72103", "4200a72103"),
            ("wrong stride", "42042108", "42082108"),
            ("count two rows", "41016a2104", "41026a2104"),
        ]
    reject_wasm(folder, receipt, cases, isolated=True)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    capture = receipt["function"] == "cg_scan_capture_edge"
    assert not any("table length is unchanged" in a.lower() for a in receipt["assumptions"])
    assert any("The slice length is unchanged." in a and "the table with any appended row" in a
               for a in receipt["assumptions"])
    source(folder, capture)
    signature(folder, receipt, 1 if capture else 3)
    if not capture:
        shapes()
    subprocess.run(["node", TESTS / "scan_edge.mjs", folder], check=True)
    mutations(folder, receipt, capture)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
