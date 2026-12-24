"""Check statements that run after a table walk, on the cursor it leaves behind."""
import json
from pathlib import Path
import subprocess

from trusted import capture

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


ROOT = Path(__file__).resolve().parents[1]
NAMES = {"cc_cursor_symbol", "validation_array_type", "check_storage_type"}

# The walk sits in one of several branches. What follows it is also
# reached without the walk, so the entry already notices a change there.
STORAGE = {
    "enter": [
        ("name kind", "ac42115104", "ac42105104"),
        ("member kind", "ac4215520d00", "ac4214520d00"),
        ("index kind", "ac4216520d00", "ac4217520d00"),
        ("dereference kind", "ac4212520d00", "ac4213520d00"),
        ("operator", "2903004217520d00", "2903004216520d00"),
    ],
    "stop": [
        ("array kind", "290300420551", "290300420451"),
        ("reference kind", "4207510541000b450d01", "4206510541000b450d01"),
        ("end of the walk", "03402003420059", "03402003420055"),
    ],
    "step": [
        ("element column", "41086a410810fd17410810fd1729030021030c000b", "41106a410810fd17410810fd1729030021030c000b"),
    ],
}


def fixture(goosew):
    """Compare the captured tree with the extracted model where no compiler example covers the shape."""
    source = Path(__file__).with_suffix(".goose")
    good = lambda n: f"S.Good{{S.Word{{{n}n}}}}"
    cases = {
        # Rows are kind, next, flag and value.
        "several_breaks": [
            ("[],[],Z.mask(64n)", good(7)),
            ("[],[],0n", "S.Fault{}"),
            ("[[0n,0n,5n,0n]],[[0n,0n,0n,1n]],0n", good(0)),
            ("[[0n,0n,5n,0n]],[[0n,0n,0n,4n]],0n", good(5)),
            ("[[0n,0n,5n,0n]],[],0n", "S.Fault{}"),
            ("[[0n,0n,6n,0n]],[],0n", good(9)),
            ("[[0n,1n,0n,0n],[0n,0n,3n,1n]],[[0n,0n,0n,8n],[0n,0n,0n,2n]],0n", good(3)),
            ("[[0n,0n,3n,2n],[0n,0n,0n,0n],[0n,0n,3n,1n]],[[0n],[0n],[0n,0n,0n,1n]],0n", good(2)),
            ("[[0n,Z.mask(64n),0n,0n]],[],0n", good(7)),
            ("[[0n,0n,0n,0n]],[],0n", "S.Fault{}"),  # cycle
        ],
        "final_row": [  # only the first table is an input
            ("[],Z.mask(64n)", "S.Fault{}"),
            ("[[0n,1n,1n,0n],[0n,6n,4n,1n]],0n", good(6)),
            ("[[0n,1n,1n,0n],[0n,6n,4n,2n]],0n", good(4)),
            ("[[0n,5n,1n,0n]],0n", "S.Fault{}"),
        ],
        "two_walks": [
            ("[],[],0n", "S.Fault{}"),
            ("[[0n,5n,0n,0n]],[],0n", good(0)),
            ("[[0n,1n,1n,0n],[0n,2n,7n,0n],[0n,0n,0n,0n]],[],0n", good(2)),
            ("[[0n,1n,1n,0n],[0n,Z.mask(64n),7n,0n]],[],0n", good(0)),
            ("[[0n,1n,1n,2n],[0n,Z.mask(64n),7n,0n]],[[0n,0n,0n,0n],[0n,0n,7n,0n]],0n", good(0)),
            ("[[0n,1n,0n,2n]],[[0n,0n,0n,0n],[0n,0n,6n,0n]],0n", good(1)),
            ("[[0n,1n,0n,2n]],[[0n,1n,7n,0n],[0n,2n,7n,0n],[0n,3n,7n,0n],[0n,0n,0n,0n]],0n", good(3)),
            ("[[0n,1n,1n,0n]],[],0n", "S.Fault{}"),
            ("[[0n,1n,0n,2n]],[],0n", "S.Fault{}"),
            ("[[0n,1n,1n,0n],[0n,1n,7n,0n]],[],0n", "S.Fault{}"),  # cycle
        ],
        "branch_breaks": [  # only the first table is an input
            ("[],0n", good(7)),
            ("[],1n", "S.Fault{}"),
            ("[[0n],[0n,2n,0n,0n],[0n,0n,3n,0n]],1n", good(2)),
            ("[[0n],[0n,2n,0n,0n],[0n,0n,4n,0n]],1n", good(9)),
            ("[[0n],[0n,Z.mask(64n),0n,0n]],1n", good(7)),
            ("[[0n],[0n,1n,0n,0n]],1n", "S.Fault{}"),  # cycle
        ],
    }
    for name, rows in cases.items():
        out = subprocess.check_output([ROOT / "gooxedo", "goals", "--library", source, name],
                                      text=True, stderr=subprocess.DEVNULL)
        check_examples(Path(out.splitlines()[-1]), [(args, True, answer) for args, answer in rows], model=True)
    ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    refused = {
        "mutable_local": "expected an immutable local after a",
        "changed_cursor": "expected an immutable local after a",
        "nested_guard": "expected a single return in a guard after a",
        "second_loop": "expected an immutable local after a",
    }
    for name, reason in refused.items():
        try:
            capture.capture_root(ir, roots[name])
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError(f"captured {name}")
        model = subprocess.run([ROOT / "gooxedo", "model", "--library", source, name], capture_output=True, text=True)
        assert model.returncode and "after a walk" in model.stderr, model
    # A name that a later loop needs again is refused by the extractor alone.
    # A loop whose visits would be counted in another table is refused by the
    # capture.
    limits = {
        "breaks_twice": "loop after a walk with several exits",
        "walks_inside": None,
        "scans_words": None,
    }
    for name, reason in limits.items():
        try:
            capture.capture_root(ir, roots[name])
        except ValueError as exc:
            assert reason is not None and reason in str(exc), exc
        else:
            assert reason is None, f"captured {name}"
        model = subprocess.run([ROOT / "gooxedo", "model", "--library", source, name], capture_output=True, text=True)
        assert model.returncode and "Traceback" not in model.stderr, (name, model)
    # Both read a walk in a block of a recursive function. Each level of its
    # calls starts the walk again, with a visit for every row.
    captured = "\n".join(map(str, capture.capture_root(ir, roots["calls_itself"]).definitions))
    model = subprocess.run([ROOT / "gooxedo", "model", "--library", source, "calls_itself"], capture_output=True, text=True, check=True).stdout
    assert captured.count("G.Walk{") == 1 and "G.Limited{9n" in captured
    assert "deep0(S.allowed(9n,v1),1n" in model and "deep0(1n+n, 0n, S.visits(S.member(v0, 0n))" in model, model
    print("Capture and extractor refused", len(refused) + len(limits), "other continuations")


def source_changes(ir, root):
    """Change the exit, the cursor and each statement after the loop."""
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    guard = nodes[loop["next"]]
    nested = guard["next"] == -1  # the block of the walk runs on into the rest of the function
    returned = [n for n in nodes.values() if n["kind"] == 33 and n["token"] > guard["token"]]
    last = max(returned, key=lambda n: n["token"]) if nested else nodes[guard["next"]]
    answer = nodes[nodes[guard["right"]]["first"]]
    step = nodes[nodes[loop["right"]]["first"]]
    cursor = nodes[step["left"]]
    decl, = (n for n in nodes.values() if n["kind"] == 10 and n["symbol"] == cursor["symbol"])
    uses = [n for n in nodes.values() if n["kind"] == 17 and n["symbol"] == cursor["symbol"]
            and n["token"] > guard["token"]]
    assert guard["kind"] == 27 and last["kind"] == answer["kind"] == 33 and len(uses) >= 3
    changes = [(n, "symbol", -1) for n in uses]
    changes += [(guard, "third", guard["right"]), (guard, "type_id", 1),
                (guard, "coerced_type", 1), (guard, "captures", 1), (nodes[guard["right"]], "next", last["id"]),
                (nodes[guard["right"]], "kind", 27), (answer, "next", last["id"]),
                (last, "kind", 34), (loop, "third", guard["right"]), (decl, "flags", decl["flags"] ^ 1),
                (cursor, "symbol", root)]
    if not nested:
        changes.append((guard, "next", -1))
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
    elif record["function"] == "check_storage_type":
        row = lambda **c: "[" + ",".join(str(c.get(k, "0n")) for k in
            ("integer", "flags", "kind", "a", "b", "c", "d", "left", "e", "f", "type", "symbol")) + "]"
        word = lambda n: f"S.Good{{S.Word{{{n}n}}}}"
        low = "Z.mask(32n)"
        base = row(type="9n")
        check_examples(folder, [
            ("[],[],[],0n", False, "S.Fault{}"),
            (f"[{row(kind='17n', symbol='1n', type='4n')}],[],[[0n,3n],[0n,8n]],0n", True, word(8)),
            (f"[{row(kind='17n', symbol='2n', type='4n')}],[],[[0n,3n],[0n,8n]],0n", True, word(4)),
            (f"[{row(kind='17n', symbol=low, type='4n')}],[],[[0n,3n]],0n", True, word(4)),
            (f"[{row(kind='21n', symbol='1n')},{base}],[],[],0n", True, word(9)),
            (f"[{row(kind='21n', symbol='2n')},{base}],[],[],0n", False, "S.Fault{}"),
            (f"[{row(kind='21n', symbol=low, type='4n')}],[],[],0n", True, word(4)),
            # An index follows references, then tests the type it finds.
            (f"[{row(kind='22n', left='1n')},{row(type='1n')}],[[5n,6n],[7n,2n],[7n,0n]],[],0n", True, word(6)),
            (f"[{row(kind='22n', left='1n')},{row()}],[[6n,7n]],[],0n", True, word(7)),
            (f"[{row(kind='22n', left='1n', type='4n')},{row()}],[[4n,7n]],[],0n", True, word(4)),
            (f"[{row(kind='22n', left='1n', type='4n')},{row(type=low)}],[],[],0n", True, word(4)),
            (f"[{row(kind='22n', left='1n')},{row()}],[[7n,0n]],[],0n", False, "S.Fault{}"),  # cycle
            (f"[{row(kind='22n', left='1n')}],[[5n,1n]],[],0n", False, "S.Fault{}"),
            (f"[{row(kind='18n', integer='23n', left='1n')},{row()}],[[7n,3n]],[],0n", True, word(3)),
            (f"[{row(kind='18n', integer='23n', left='1n', type='4n')},{row()}],[[6n,3n]],[],0n", True, word(4)),
            (f"[{row(kind='18n', integer='23n', left='1n', type='4n')},{row(type=low)}],[],[],0n", True, word(4)),
            (f"[{row(kind='18n', integer='23n', left='1n')},{row()}],[],[],0n", False, "S.Fault{}"),
            (f"[{row(kind='18n', integer='22n', left='9n', type='4n')}],[],[],0n", True, word(4)),
        ], model=True)
        source_changes(ir, root)
        for goal, cases in STORAGE.items():
            reject_wasm(folder, record, cases, goal)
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
