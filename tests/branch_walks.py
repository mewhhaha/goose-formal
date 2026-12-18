"""Cross-check control flow, checked tree and emitted instructions."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from closed_terms import ClosedBook
from changes import checked_rows, reject_ir, reject_wasm


NAMES = {"life_storage_path", "life_frame_for"}


def check_examples(folder, cases):
    """Check both entry and actual capture, including rejected inputs."""
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        terms = ["import Base", "import ./Semantics.bend as S", "import ./Signed.bend as Z",
                 "import ./Goose.bend as G", "import ./Capture.bend as C", "import ./Requires.bend as R"]
        for i, (args, _, _) in enumerate(cases):
            for name, expr in (("allow", "R.entry()"), ("answer", "C.tree()")):
                terms.append(f"\ndef {name}{i}() -> S.Value:\n  G.eval({expr},C.inputs({args}),S.Exact{{}})")
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        book = ClosedBook((case / "Cases.bendtt").read_text())
        for i, (args, allowed, answer) in enumerate(cases):
            for name, expected in (("allow", allowed), ("answer", answer)):
                if isinstance(expected, bool):
                    expected = f"S.Good{{S.Bit{{{expected}{{}}}}}}"
                value = book.quote(book.invoke(f"{name}{i}", ())).pretty()
                assert value == expected, (args, name, value, expected)
    print("Checked", len(cases), "entry and source evaluation pairs")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    item = nodes[nodes[loop["right"]]["first"]]
    guard = nodes[item["next"]]
    index = nodes[item["right"]]
    if index["kind"] in (18, 21):
        index = nodes[index["left"]]
    changes = [(item, "flags", item["flags"] | 1), (nodes[index["right"]], "symbol", -1)]
    for action in nodes.values():
        if action["kind"] in (34, 35):
            changes.append((action, "symbol", root))
        if action["kind"] == 36:
            changes.append((nodes[action["left"]], "symbol", item["symbol"]))
    if record["function"] == "life_storage_path":
        check_examples(folder, [
            ("[],Z.mask(64n)", True, False),
            ("[],0n", False, "S.Fault{}"),
            ("[[0n,0n,21n]],0n", False, "S.Fault{}"),  # cycle
            ("[[0n,0n,22n,0n,0n,0n,0n,2n]],0n", False, "S.Fault{}"),
            ("[[0n,0n,22n,0n,0n,0n,0n,1n],[23n,0n,18n]],0n", True, True),
            ("[[0n,0n,17n,0n,0n,0n,0n,2n]],0n", True, True),
        ])
        body = nodes[guard["right"]]
        changes.extend([(guard, "third", guard["right"]), (guard, "type_id", 1),
                        (nodes[body["first"]], "symbol", loop["id"])])
        reject_wasm(folder, record, [
            ("wrong name exit", "4211520d0041012102", "4211520d0041002102"),
            ("different unary operation", "4217520d00", "4216520d00"),
            ("missing index case", "4216510d00", "4215510d00"),
        ], "stop")
        reject_wasm(folder, record, [
            ("unsigned link", "280200ac21050c00", "280200ad21050c00"),
            ("wrong successor", "41246a410410fd17", "41286a410410fd17"),
        ], "next")
    elif record["function"] == "life_frame_for":
        check_examples(folder, [
            ("[],[],0n,0n,0n", False, "S.Fault{}"),
            ("[[]],[],1n,0n,0n", False, "S.Fault{}"),
            ("[[]],[[],[7n,1n]],1n,0n,0n", False, "S.Fault{}"),
            ("[[]],[[],[0n,0n],[2n,1n]],2n,1n,0n", True, "S.Good{S.Word{1n}}"),
            ("[[]],[[],[1n,0n],[2n,1n]],2n,1n,0n", True, "S.Good{S.Word{2n}}"),
        ])
        reject_wasm(folder, record, [
            ("global flag", "420283420052", "420183420052"),
            ("wrong owner", "41386a410810fd17", "41306a410810fd17"),
        ], "load")
        reject_wasm(folder, record, [
            ("island match", "0051450d002008240b", "0052450d002008240b"),
            ("return initial symbol", "200521030c03", "200221030c03"),
        ], "stop")
        reject_wasm(folder, record, [
            ("wrong parent", "41c00510fd1741086a", "41c00510fd1741006a"),
        ], "next")
    reject_ir(ir, root, changes)
