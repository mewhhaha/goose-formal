"""Check statements that run after a table walk, on the cursor it leaves behind."""
import json
from pathlib import Path
import subprocess

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


NAMES = {"cc_cursor_symbol", "validation_array_type"}


def source_changes(ir, root):
    """Change the exit, the cursor and each statement after the loop."""
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    guard = nodes[loop["next"]]
    last = nodes[guard["next"]]
    answer = nodes[nodes[guard["right"]]["first"]]
    step = nodes[nodes[loop["right"]]["first"]]
    cursor = nodes[step["left"]]
    decl, = (n for n in nodes.values() if n["kind"] == 10 and n["symbol"] == cursor["symbol"])
    uses = [n for n in nodes.values() if n["kind"] == 17 and n["symbol"] == cursor["symbol"]
            and n["token"] > guard["token"]]
    assert guard["kind"] == 27 and last["kind"] == answer["kind"] == 33 and len(uses) >= 3
    changes = [(n, "symbol", -1) for n in uses]
    changes += [(guard, "third", guard["right"]), (guard, "type_id", 1), (guard, "next", -1),
                (nodes[guard["right"]], "kind", 27), (answer, "next", last["id"]),
                (last, "kind", 34), (loop, "third", guard["right"]), (decl, "flags", decl["flags"] ^ 1),
                (cursor, "symbol", root)]
    reject_ir(ir, root, changes)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    miss = "S.Good{S.Limit{True{}, 0n}}"
    if record["function"] == "cc_cursor_symbol":
        deref = "[23n,0n,18n,0n,0n,0n,0n,"
        name = "[0n,0n,17n,0n,0n,0n,0n,0n,0n,0n,0n,5n]"
        check_examples(folder, [
            ("[],Z.mask(64n)", True, miss),
            ("[],0n", False, "S.Fault{}"),
            (f"[{name}],0n", True, "S.Good{S.Word{5n}}"),
            (f"[{deref}1n],{name}],0n", True, "S.Good{S.Word{5n}}"),
            (f"[{deref}Z.mask(32n)]],0n", True, miss),
            (f"[{deref}0n]],0n", False, "S.Fault{}"),  # cycle
            (f"[{deref}1n]],0n", False, "S.Fault{}"),
            ("[[22n,0n,18n]],0n", True, miss),
        ])
        source_changes(ir, root)
        reject_wasm(folder, record, [
            ("name kind after the loop", "ac4211510541000b", "ac4210510541000b"),
            ("dereference kind", "ac4212510541000b", "ac4213510541000b"),
            ("operator", "290300421751", "290300421651"),
            ("symbol column", "41346a410410fd17", "41386a410410fd17"),
            ("unsigned symbol", "ac21020c010b", "ad21020c010b"),
            ("miss", "427f21020c000b", "420021020c000b"),
        ], "stop")
        reject_wasm(folder, record, [
            ("wrong successor", "41246a410410fd17", "41286a410410fd17"),
            ("unsigned link", "ac21030c000b", "ad21030c000b"),
        ], "step")
    else:
        assert record["function"] == "validation_array_type"
        node = "[[0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,%s]],"
        check_examples(folder, [
            ("[],[],Z.mask(64n)", True, miss),
            ("[],[],0n", False, "S.Fault{}"),
            (node % "Z.mask(32n)" + "[],0n", True, miss),
            (node % "0n" + "[],0n", False, "S.Fault{}"),
            (node % "1n" + "[[0n],[7n,2n],[6n]],0n", True, "S.Good{S.Word{2n}}"),
            (node % "1n" + "[[0n],[7n,2n],[5n]],0n", True, "S.Good{S.Word{2n}}"),
            (node % "1n" + "[[0n],[7n,0n]],0n", True, miss),
            (node % "0n" + "[[7n,0n]],0n", False, "S.Fault{}"),  # cycle
            (node % "0n" + "[[7n,Z.mask(64n)]],0n", True, miss),
        ])
        source_changes(ir, root)
        reject_wasm(folder, record, [
            ("node type column", "41306a410410fd17", "41346a410410fd17"),
            ("unsigned node type", "ac2103", "ad2103"),
        ], "enter")
        reject_wasm(folder, record, [
            ("reference kind", "290300420751", "290300420651"),
            ("array kind", "290300420551", "290300420451"),
            ("slice kind", "290300420651", "290300420851"),
            ("returned start", "200321020c01", "200121020c01"),
        ], "stop")
        reject_wasm(folder, record, [
            ("element column", "41086a410810fd17", "41106a410810fd17"),
        ], "step")
