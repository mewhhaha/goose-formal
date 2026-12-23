"""Check the hash of one type through the record embedded in its worker."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel, syntax

ROOT = Path(__file__).resolve().parent.parent


def chain(nodes, first):
    while first >= 0:
        yield nodes[first]
        first = nodes[first]["next"]


def rejected(message, check, *args):
    try:
        check(*args)
    except ValueError as error:
        assert message in str(error), error
    else:
        raise AssertionError(f"accepted a change: {message}")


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
    # A call must keep both arguments.
    changes.append((nodes[calls[1]["first"]], "next", -1))
    reject_ir(ir, root, changes)

    # Without one of the two reads the projection alone still sees a valid
    # program. The comparison with the parsed source must reject it.
    files = syntax.collect(body.checked_rows, list(receipt["sources_sha256"]))
    syntax.check_syntax(body.evidence, body.checked_rows, files, receipt["wasm"])
    prior = calls[1]["next"]
    calls[1]["next"] = calls[2]["next"]
    dropped = capture.capture_root(ir, root)
    rejected("differs from checked syntax", syntax.check_syntax, dropped.evidence, dropped.checked_rows,
             files, receipt["wasm"])
    calls[1]["next"] = prior

    for goal, label, before, after in [
        ("before", "wrong marker", "80fa00852115", "80f900852115"),
        ("reloaded", "read the first table twice", "4194016a", "418c016a"),
    ]:
        reject_wasm(folder, receipt, [(label, before, after)], goal, isolated=True)


def embedded():
    """Check a record stored after other fields of its parent."""
    source = ROOT / "examples/embedded"
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source / "embedded.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    folders = {row["function"]: module.parent / f"function-{row['root']}"
               for row in json.loads(module.read_bytes())["functions"]}
    folder = folders["twice"]
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert any("counter.last at byte 14, counter.steps at byte 22" in a for a in receipt["assumptions"])
    reject_wasm(folder, receipt, [
        ("update a different field", "410d6a21032001", "41056a21032001"),
        ("write the value to the next lane", "2002210502402003210420042005370301",
         "2002210502402003210420042005370309"),
    ], "execution")

    # Change the receipt and the capture together, so the comparison between
    # them passes and the layout rules themselves must reject the record.
    evidence = json.loads((folder / "capture.json").read_bytes())
    cases = [
        ("parent offset", lambda f: f.update(offset=5)),
        ("ordinal", lambda f: f.update(ordinal=1)),
        ("inner offset", lambda f: f["record"]["observed"][0].update(offset=9)),
        ("lost lane", lambda f: f["record"]["observed"].pop()),
        ("inner size", lambda f: f["record"].update(bytes=16)),
        ("scalar", lambda f: f.pop("record")),
    ]
    with tempfile.TemporaryDirectory() as directory:
        case = Path(directory) / "case"
        shutil.copytree(folder, case)
        kernel.audit(case, receipt["wasm"], receipt["signature"], "twice", receipt.get("contracts"))
        for label, edit in cases:
            changed, signature = copy.deepcopy((evidence, receipt["signature"]))
            edit(signature["projected"]["observed"][0])
            changed["functions"][0]["projected"] = signature["projected"]
            (case / "capture.json").write_text(json.dumps(changed))
            try:
                kernel.audit(case, receipt["wasm"], signature, "twice", receipt.get("contracts"))
            except ValueError as error:
                assert "differs from proof signature" not in str(error), (label, error)
                print("Rejected", label, "-", error)
            else:
                raise AssertionError(f"accepted a changed {label}")
