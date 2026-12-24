"""Check the hash of a field's number, or of the name that a borrowed text holds."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm, tell_apart
from hash_type import chain
from trusted import kernel


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "life_fpw_field_ord"
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    source(folder)
    statements(folder, receipt)
    for goal, cases in [
        ("FieldWords.before", [("wrong marker", "427f85210f", "427e85210f")]),
        ("FieldReads.asked", [
            ("unsigned test of the number", "4200590d00200041b00110fd1741046a", "42005a0d00200041b00110fd1741046a")]),
        ("FieldReads.spanned", [
            ("another text", "41b00110fd17412c6a", "41b00110fd1741246a"),
            ("start at another column", "2010412010fd1741086a", "2010412010fd1741046a"),
            ("signed bound of the end", "2004200556200520", "2004200555200520")]),
        ("FieldReads.called", [
            ("negative length", "200520047d4220", "200420057d4220")]),
    ]:
        reject_wasm(folder, receipt, cases, goal, isolated=True)


def source(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    inside, pending = [], [nodes[root]["right"]]
    while pending:
        n = nodes[pending.pop()]
        inside.append(n)
        pending.extend(n[k] for k in ("left", "right", "third", "first", "next") if n[k] >= 0)
    names = sorted((ir["tokens"][n["token"]]["text"], n["id"]) for n in inside if n["kind"] == 20 and n["type_id"] == 0)
    assert [name for name, _ in names] == ["cache_sp_bytes", "cache_sp_i64", "cache_sp_i64"]
    call = nodes[names[0][1]]
    borrow, part = chain(nodes, call["first"])
    member = nodes[borrow["left"]]
    text = nodes[part["left"]]
    start, end = nodes[part["right"]], nodes[part["third"]]
    assert [n["kind"] for n in (part, text, start, end)] == [23, 21, 21, 21]
    context, worker = (r["fields"] for r in body.records)
    reject_ir(ir, root, [
        (member, "symbol", worker[1]), (borrow, "integer", 23), (borrow, "flags", 0),
        # The text has to be the bytes of the borrowed record.
        (text, "symbol", context[5]), (text, "type_id", 5), (nodes[text["left"]], "type_id", member["type_id"]),
        (part, "type_id", 5), (part, "left", start["id"]), (borrow, "next", -1), (borrow, "next", text["id"]),
    ])
    tell_apart(ir, root, body, [(start, "symbol", end["symbol"]), (end, "symbol", start["symbol"]),
                                (part, "third", -1)])


def statements(folder, receipt):
    """The audit derives the text's place and the loop bound from the archived rows."""
    raw = json.loads((folder / "capture.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    limit = "(Goose_3a_trips Capture_3a_tree "
    assert limit in proof

    def audit(change=None, text=proof):
        evidence, signature = copy.deepcopy((raw, receipt["signature"]))
        if change:
            change(signature["projected"]["observed"], evidence["functions"][0])
            evidence["functions"][0]["projected"] = signature["projected"]
        with tempfile.TemporaryDirectory() as directory:
            case = Path(directory) / "case"
            shutil.copytree(folder, case)
            (case / "capture.json").write_text(json.dumps(evidence))
            (case / "Proof.bendtt").write_text(text)
            kernel.audit(case, receipt["wasm"], signature, receipt["function"], receipt["contracts"])

    audit()
    nodes, tokens, name, canon = range(4)
    ordinal = {i: f["ordinal"] for i, f in enumerate(receipt["signature"]["projected"]["observed"])}
    changes = [
        ("text at another offset", lambda f, fn: f[name].update(offset=52)),
        ("text without its rows", lambda f, fn: f[name].pop("table")),
        ("text of wider rows", lambda f, fn: f[name]["table"].update(row=4, stride=4)),
        ("exclusive text", lambda f, fn: f[name]["table"].update(mode="mutable")),
        ("limit from the tokens", lambda f, fn: fn.update(walk=[0, ordinal[tokens]])),
        ("no limit", lambda f, fn: fn.pop("walk")),
    ]
    for label, change in changes:
        try:
            audit(change)
        except ValueError as error:
            print("Rejected", label, "-", str(error)[:90])
        else:
            raise AssertionError(f"accepted {label}")
    # A limit that the source does not give is no part of the statement.
    lines = proof.splitlines()
    at, = (i for i, line in enumerate(lines) if line.startswith("Target_3a_execution : "))
    lines[at] = lines[at].replace(limit, "(Goose_3a_trips LAWS_3a_tree ")
    try:
        audit(text="\n".join(lines) + "\n")
    except ValueError as error:
        assert "execution" in str(error), error
    else:
        raise AssertionError("accepted a loop limit from another tree")
