"""Check the frame-owner walk on the compiler itself."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from receiver_tables import constructor, program_files
from trusted import contracts, kernel


def rows(folder):
    ir, root, capture = checked_rows(folder)
    nodes = ir["nodes"]

    def text(n):
        return ir["tokens"][n["token"]]["text"]

    first = nodes[nodes[nodes[root]["right"]]["first"]]
    cursor = nodes[first["next"]]
    loop = nodes[cursor["next"]]
    final = nodes[loop["next"]]
    assert (text(first), text(cursor), text(loop), text(final)) == ("if", "current", "while", "return")
    stop = nodes[nodes[loop["right"]]["first"]]
    advance = nodes[stop["next"]]
    either = nodes[stop["left"]]
    call, missing = nodes[either["left"]], nodes[either["right"]]
    assert text(call) == "cg_byte_record" and text(missing) == "<"
    link = nodes[advance["right"]]
    node = nodes[link["left"]]
    tail = nodes[node["right"]]
    assert text(link) == "type_id" and text(tail) == "tail"
    grows = nodes[nodes[final["first"]]["right"]]
    key = nodes[nodes[call["first"]]["next"]]
    reject_ir(ir, root, [
        (nodes[first["left"]], "type_id", 5), (nodes[loop["left"]], "type_id", 5),
        (call, "type_id", 5), (key, "type_id", 4), (missing, "type_id", 5),
        (link, "type_id", 5), (node, "type_id", 20), (tail, "type_id", 4), (nodes[advance["left"]], "type_id", 4),
        (grows, "type_id", 5), (nodes[nodes[grows["left"]]["left"]], "type_id", 4)])

    # The condition follows the same chain as the walk. Compare every
    # part with the exported proof.
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    entry, = (r for r in rules if r["function"] == "cg_frame_owner")
    along = entry["requires"]
    assert along[0] == "along" and len(along) == 6

    def refuse(label, reason):
        req = contracts.parse_contracts(json.dumps(rules).encode(), capture.evidence)
        try:
            req.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert reason in str(exc), (label, str(exc))
        else:
            raise AssertionError(f"accepted {label}")

    changed = [
        (2, ["field", "p", "types"], "another table for the bound"),
        (3, along[3][1], "a walk past the end of the type table"),
        (4, along[4][1], "a tail field without a bound"),
        (4, along[4][2], "a query without its condition"),
        (5, along[5][2], "a step that never leaves the types"),
    ]
    for k, wrong, label in changed:
        old, along[k] = along[k], wrong
        refuse(label, "definition in BendTT")
        along[k] = old

    # Reject a key, table, test or successor of the wrong kind before
    # any proof is read.
    for k, wrong, reason in [
            (1, "p", "i64 key parameter"), (2, "id", "observed table"),
            (3, "id", "two Boolean conditions"), (4, "id", "two Boolean conditions"),
            (5, ["==", "id", 1], "i64 successor")]:
        old, along[k] = along[k], wrong
        try:
            contracts.parse_contracts(json.dumps(rules).encode(), capture.evidence)
        except ValueError as exc:
            assert reason in str(exc), str(exc)
        else:
            raise AssertionError(f"accepted argument {k} as {wrong}")
        along[k] = old
    print("Rejected", len(changed) + 5, "changes to the chain condition")


def entries(folder):
    """Evaluate the entry condition on chains that end, leave the table or repeat."""
    # A type that is no struct asks nothing of the tables. The condition
    # refuses a tail outside the node table even if a cached answer would
    # stop the program before it reads that tail. A cycle never meets the
    # end of its chain, so it has no answer at all. Neither does a last
    # struct without a tail if the chain has already used every node. The
    # program stops there, but the condition takes one more step.
    expected = {**dict.fromkeys(["chain", "exhausted", "frozen", "scalar", "outside"], True),
                "missing": False, "skipped": False, "cycle": None, "negative": None}
    tests = Path(__file__).parent
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        program_files(folder, case)
        for name in ("ReceiverTables.bend", "ReceiverWalk.bend", "FrameOwnerEntry.bend"):
            shutil.copyfile(tests / name, case / name)
        subprocess.run(["bend", "FrameOwnerEntry.bend", "-o", "Entry.bendtt"], cwd=case, check=True)
        text = (case / "Entry.bendtt").read_text()
    for name, answer in expected.items():
        book = ClosedBook(text)
        book.fuel = 10_000_000
        result = book.quote(book.invoke(name, ()))
        if answer is None:
            assert constructor(result) == "Fault", name
        else:
            bit, = result.args
            assert constructor(bit.args[0]) == str(answer), name
    print("Evaluated the chain condition on", len(expected), "pairs of tables")


def mutations(folder, record):
    reject_wasm(folder, record, [
        ("another kind before the walk", "2009420852450d00", "2009420752450d00"),
    ], "settled")
    reject_wasm(folder, record, [
        ("another kind in the walk", "200a420851450d01", "200a420751450d01"),
    ], "visit")
    reject_wasm(folder, record, [
        ("accept a tail at index zero", "4200530b450d0041002102", "4201530b450d0041002102"),
        ("follow the symbol of the tail", "41306a410410fd17", "41346a410410fd17"),
        ("answer yes at a missing tail", "0d00410021020c030b", "0d00410121020c030b"),
    ], "answer")
    reject_wasm(folder, record, [
        ("own a fixed array of length zero", "4200530541000b0b2103", "4201530541000b0b2103"),
        ("grow a bounded array", "2903004204510b0541000b2102", "2903004202510b0541000b2102"),
    ], "finished")
    reject_wasm(folder, record, [
        ("advance the query by another link", "41206a410410fd17410410fd17280200ac2106",
         "41246a410410fd17410410fd17280200ac2106"),
    ], "advance", callee="cg_byte_record")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    rows(folder)
    entries(folder)
    mutations(folder, record)
