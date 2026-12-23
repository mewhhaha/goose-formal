"""Check the hash of one type through the record embedded in its worker."""
import copy
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel


def chain(nodes, first):
    while first >= 0:
        yield nodes[first]
        first = nodes[first]["next"]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "life_fpw_hash_type"
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["type_id"] == 0
             and ir["tokens"][n["token"]]["text"] == "cache_sp_i64"]
    assert len(calls) == 3
    changes = []
    for call in calls:
        borrow, value = chain(nodes, call["first"])
        member = nodes[borrow["left"]]
        deref = nodes[member["left"]]
        parent = nodes[deref["left"]]
        source = nodes[value["left"]]
        fields = body.records[1]["fields"]
        changes.extend([
            (member, "symbol", fields[1]), (member, "type_id", 5),
            (borrow, "integer", 23), (borrow, "flags", 0), (borrow, "type_id", parent["type_id"]),
            (deref, "integer", 49), (deref, "type_id", member["type_id"]),
            (parent, "symbol", -1),
            (call, "symbol", root), (source, "type_id", 4),
        ])
    # Dropping an argument or the second call must not leave a valid tree.
    changes.append((nodes[calls[1]["first"]], "next", -1))
    reject_ir(ir, root, changes)

    # Move the embedded record or claim another ordinal in the checked layout.
    signature = receipt["signature"]
    for label, edit in [("offset", lambda f: f.update(offset=8)), ("ordinal", lambda f: f.update(ordinal=1)),
                        ("lane", lambda f: f["record"]["observed"][3].update(offset=16)),
                        ("scalar", lambda f: f.pop("record"))]:
        changed = copy.deepcopy(signature)
        edit(changed["projected"]["others"][0]["observed"][0])
        try:
            kernel.audit(folder, receipt["wasm"], changed, receipt["function"], receipt.get("contracts"))
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted a changed embedded {label}")

    for goal, label, before, after in [
        ("before", "wrong marker", "80fa00852115", "80f900852115"),
        ("reloaded", "read the first table twice", "4194016a", "418c016a"),
    ]:
        reject_wasm(folder, receipt, [(label, before, after)], goal, isolated=True)
