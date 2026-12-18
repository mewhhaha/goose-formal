"""Check signed linked cursors in both the checked tree and actual Wasm."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from trusted import contracts, kernel

from closed_terms import ClosedBook
from changes import checked_rows, reject_ir, reject_wasm


def cursor(folder):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    decl, = (n for n in nodes.values() if n["next"] == loop["id"] and n["kind"] == 10)
    step, = (n for n in nodes.values() if n["kind"] == 36)
    guard = nodes[loop["left"]]
    link = nodes[step["right"]]
    index = nodes[nodes[link["left"]]["right"]]
    reject_ir(ir, root, [
        (decl, "type_id", 5), (nodes[decl["right"]], "type_id", 5),
        (nodes[guard["left"]], "type_id", 5), (nodes[guard["right"]], "type_id", 5),
        (index, "type_id", 5), (index, "symbol", -1), (link, "type_id", 5),
        (nodes[step["left"]], "symbol", -1), (nodes[step["left"]], "type_id", 5),
    ])


def linked_rows(folder, record):
    _, _, captured = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    path = rules[0]["requires"][2]
    assert path[0] == "linked-rows"
    for index, wrong in [(2, "root"), (3, "set"), (4, "next"), (5, ["field", "l", "sets"])]:
        previous, path[index] = path[index], wrong
        req = contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        path[index] = previous
        try:
            req.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "definition in BendTT" in str(exc)
        else:
            raise AssertionError(f"accepted altered linked rows contract {wrong}")

    for index, wrong in [(2, "unobserved"), (3, True), (4, "class_frame"), (5, "set")]:
        previous, path[index] = path[index], wrong
        try:
            contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted ill-typed linked rows contract {wrong}")
        path[index] = previous

    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        shutil.copyfile(Path(__file__).with_name("linked_rows.bend"), case / "linked_rows.bend")
        subprocess.run(["bend", "linked_rows.bend", "--verdict"], check=True, cwd=case)
    print("Rejected 8 changed or ill-typed row contracts")
    reject_wasm(folder, record, [
        ("unsigned root", "280200ac22072006", "280200ad22072006"),
        ("wrong class column", "41346a410410fd17", "41386a410410fd17"),
        ("skip frame zero", "41004e450d00", "41004a450d00"),
        ("alternate stride", "2008a7411b6c6a", "2008a7411a6c6a"),
        ("root stride", "2007a7413f6c6a", "2007a7413e6c6a"),
        ("wrong early return", "410121020c03", "410021020c03"),
    ], "next")


def divergence(folder, record):
    ir, root, _ = checked_rows(folder)
    calls = [node for node in ir["nodes"].values() if node["kind"] == 20
             and ir["tokens"][node["token"]]["text"] == "cg_diverges"]
    assert len(calls) == 2
    changes = []
    for call in calls:
        receiver = ir["nodes"][call["first"]]
        index = ir["nodes"][receiver["next"]]
        changes.extend([(call, "type_id", 5), (receiver, "type_id", 5),
                        (index, "type_id", 1), (index, "symbol", -1)])
    reject_ir(ir, root, changes)
    for result, slot, goal in [("03", "07", "load"), ("04", "06", "next")]:
        mask = "42808080808002834200520d00410021" + result
        kind = "20" + slot + "ac422b52054100"
        reject_wasm(folder, record, [
            ("different flag", mask, mask.replace("0283", "0183")),
            ("different excluded kind", kind, kind.replace("2b52", "2c52")),
        ], goal)
    reject_wasm(folder, record, [
        ("start at left child", "41286a410410fd17", "41246a410410fd17"),
        ("wrong initial return", "2003450d00410121020c01", "2003450d00410021020c01"),
    ], "load")
    reject_wasm(folder, record, [
        ("wrong successor", "41206a410410fd17", "411c6a410410fd17"),
        ("stop at first miss", "21030c000b0b41", "21030c010b0b41"),
        ("wrong loop return", "2004450d00410121020c03", "2004450d00410021020c03"),
    ], "next")


def guarded_source(folder, record):
    """Reject changed lexical scope and reduce the actual entry checks on signed inputs."""
    ir, root, cap = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    item = nodes[nodes[loop["right"]]["first"]]
    guard = nodes[item["next"]]
    update = nodes[guard["next"]]
    key = nodes[nodes[nodes[item["right"]]["left"]]["right"]]
    reject_ir(ir, root, [
        (item, "flags", item["flags"] | 1), (item, "captures", root),
        (item, "symbol", key["symbol"]), (key, "symbol", item["symbol"]),
        (nodes[item["right"]], "symbol", nodes[update["right"]]["symbol"]),
        (guard, "third", guard["right"]), (update, "right", item["id"]),
    ])
    name = record["function"]
    contracts_bytes = (folder / "contracts.json").read_bytes()
    # Valid, observed columns can still be the wrong columns.
    source = json.loads(contracts_bytes)[0]["requires"]
    path = source
    while path[0] in ("&&", "||"):
        path = path[2]
    assert path[0] == "guarded-rows"
    proof = (folder / "Proof.bendtt").read_text()
    for pos, wrong in ((4, "next"), (6, "direct" if name == "life_slice_slot_params" else ["via", True, "kind"])):
        old, path[pos] = path[pos], wrong
        rules = json.dumps([{"function": name, "requires": source}]).encode()
        path[pos] = old
        changed = contracts.parse_contracts(rules, cap.evidence)
        try:
            changed.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "definition in BendTT" in str(exc)
        else:
            raise AssertionError(f"accepted a changed guarded lookup {wrong}")
    cases = {
        "check_namespace_in": [
            ("[],[],Z.weight(63n)", True),
            ("[],[[0n,0n,Z.weight(63n),0n,0n,0n,Z.mask(64n)]],0n", True),
            ("[],[[0n,0n,0n,0n,0n,0n,Z.mask(64n)]],0n", False),
            ("[[0n]],[[0n]],0n", False),
            ("[[0n]],[[0n,0n,0n,0n,0n,0n,Z.mask(64n)]],0n", True),
        ],
        "cg_record_has_self": [
            ("[],Z.mask(64n)", True),
            ("[[0n,0n,25n,0n,9n]],0n", True),
            ("[[0n,0n,26n,0n,1n],[0n,0n,0n,0n,0n,0n,Z.weight(31n),0n,Z.mask(32n)]],0n", True),
            ("[[0n,0n,26n,0n,1n],[0n,0n,0n,0n,0n,0n,Z.weight(31n),0n,2n]],0n", False),
            ("[[0n,0n,26n]],0n", False),
        ],
        "life_slice_slot_params": [
            ("[[0n,16n,0n,0n,7n]],[],0n", True),
            ("[[0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[[1n,9n]],0n", True),
            ("[[0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[[7n,9n]],0n", False),
            ("[[0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[[7n,Z.mask(64n)]],0n", True),
            ("[[0n,0n,0n,0n,0n,0n,Z.mask(32n)]],[[7n,1n],[6n]],0n", True),
        ],
    }[name]
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        terms = ["import Base", "import ./Semantics.bend as S", "import ./Signed.bend as Z",
                 "import ./Goose.bend as G", "import ./Capture.bend as C", "import ./Requires.bend as R"]
        for i, (args, _) in enumerate(cases):
            terms.append(f"\ndef example{i}() -> S.Value:\n  G.eval(R.entry(),C.inputs({args}),S.Exact{{}})")
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        book = ClosedBook((case / "Cases.bendtt").read_text())
        for i, (args, expected) in enumerate(cases):
            observed = book.quote(book.invoke(f"example{i}", ())).pretty()
            assert observed == f"S.Good{{S.Bit{{{expected}{{}}}}}}", (args, observed)
    print(f"Checked {len(cases)} signed entry conditions and rejected two contract mutations for {name}")


def guarded_code(folder, record):
    name = record["function"]
    if name == "check_namespace_in":
        reject_wasm(folder, record, [
            ("eager negative declaration", "2004420059047f", "200442005a047f"),
            ("return declaration", "200321020c03", "200421020c03"),
        ], "stop")
        reject_wasm(folder, record, [
            ("wrong next field", "41306a410810fd17", "41286a410810fd17"),
        ], "next")
    elif name == "cg_record_has_self":
        reject_wasm(folder, record, [
            ("eager negative child", "200541004e047f", "200541004f047f"),
            ("changed right child", "41286a410410fd17", "41246a410410fd17"),
            ("unsigned child", "2005ac22082007", "2005ad22082007"),
        ], "stop")
    else:
        reject_wasm(folder, record, [
            ("recursive flag", "421083420052", "420883420052"),
        ], "load")
        reject_wasm(folder, record, [
            ("eager negative element", "2007420059047f", "200742005a047f"),
            ("wrong element", "41b40110fd1741086a4108", "41b40110fd1741006a4108"),
            ("wrong return", "410121020c04", "410021020c04"),
        ], "stop")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if record["function"] in ("cg_record_has_self", "check_namespace_in", "life_slice_slot_params"):
        guarded_source(folder, record)
        guarded_code(folder, record)
        return
    cursor(folder)
    if record["function"] == "cg_decl_diverges":
        divergence(folder, record)
        return
    if record["function"] == "life_has_class_root":
        linked_rows(folder, record)
        return
    if record["function"] in ("check_init_binding", "cg_record_initializer"):
        reject_wasm(folder, record, [
            ("wrong miss", "427f21030c00", "420021030c00"),
            ("node stride", "2001a74106746a41c0", "2001a74105746a41c0"),
            ("head column", "41186a410410fd17410410fd172802002107", "411c6a410410fd17410410fd172802002107"),
        ], "load")
        if record["function"] == "cg_record_initializer":
            result = ("right child", "41286a410410fd17410410fd17280200ac2103",
                      "41246a410410fd17410410fd17280200ac2103")
        else:
            result = ("index", "2007ac21030c03", "2006ac21030c03")
        reject_wasm(folder, record, [
            ("unsigned symbol", "ac200251450d00", "ad200251450d00"),
            ("changed key", "ac200251450d00", "ac200151450d00"),
            result,
        ], "next")
        return
    reject_wasm(folder, record, [
        ("seed stride", "41256c6a4125", "41246c6a4125"),
        ("skip cursor zero", "20044100480d01", "200441004c0d01"),
    ], "load")
    reject_wasm(folder, record, [
        ("unsigned address", "2004ac2207", "2004ad2207"),
        ("next link stride", "21072006a72007a7411b6c", "21072006a72007a7411a6c"),
        ("wrong hit", "410121020c03", "410021020c03"),
    ], "next")
