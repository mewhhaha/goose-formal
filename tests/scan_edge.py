"""Exercise a push beside a mutable slice in the two prescan edge writers."""
import json
from pathlib import Path
import subprocess
import sys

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


def signature(folder):
    # The kernel derives the append role again. A receipt cannot omit it,
    # name the slice, or let a callee claim the reservation of the entry.
    cap = json.loads((folder / "capture.json").read_bytes())
    layout = cap["functions"][0]["projected"]
    kernel.projected_fields(cap, layout)
    table = next(f["table"] for f in layout["observed"] if f.get("table", {}).get("append"))
    stride = table["stride"]
    for key, wrong in (("append", None), ("stride", stride + 4), ("revise", True)):
        prior = dict(table)
        table.pop(key) if wrong is None else table.__setitem__(key, wrong)
        try:
            kernel.projected_fields(cap, layout)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted a changed {key}")
        table.clear()
        table.update(prior)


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
    source(folder, capture)
    signature(folder)
    subprocess.run(["node", TESTS / "scan_edge.mjs", folder], check=True)
    mutations(folder, receipt, capture)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
