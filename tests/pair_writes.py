"""Check stores to two arrays of one record, each through its own header."""
import copy
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel

ROOT = Path(__file__).resolve().parent.parent
CHANGES = {
    "mark": [("write the summary bit to the words", "100e41186a22", "100e41006a22"),
             ("store the summary mask in the word", "20028421052004", "20038421052004"),
             ("clear instead of set", "2002842105", "2002832105")],
    "erase": [("write the summary bit to the words", "100e41186a22", "100e41006a22"),
              ("clear the summary early", "4200520d00", "4200510d00"),
              ("set instead of clear", "2002427f85832105", "2002427f85842105")],
}


def verify():
    source = ROOT / "examples/bitmap/pair"
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source / "pair.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    signature = receipt["signature"]
    assert signature["keyed"] == [0, 1] and "revision" not in signature
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)

    ir, root, body = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    fields = body.records[0]["fields"]
    changes = []
    for store in [n for n in nodes.values() if n["kind"] == 36]:
        index = nodes[store["left"]]
        member = nodes[index["left"]]
        other = fields[1 - fields.index(member["symbol"])]
        changes.extend([(store, "integer", 36), (store, "symbol", root), (store, "right", index["right"]),
                        (index, "type_id", 5), (index, "third", index["right"]), (index, "integer", 1),
                        (member, "symbol", other), (member, "type_id", 9)])
    reject_ir(ir, root, changes)

    # The writable tables are part of the checked declaration. Dropping one
    # or claiming a third must fail even if the signature agrees.
    evidence = json.loads((folder / "capture.json").read_bytes())
    path = folder / "capture.json"
    original = path.read_bytes()
    try:
        for keyed in ([0], [1], [1, 0], [0, 1, 2], [0, 0, 1], [], None):
            changed, claim = copy.deepcopy((evidence, signature))
            changed["functions"][0]["keyed"] = claim["keyed"] = keyed
            path.write_text(json.dumps(changed))
            try:
                kernel.audit(folder, receipt["wasm"], claim, name, receipt.get("contracts"))
            except ValueError as error:
                assert "differs from proof signature" not in str(error), error
            else:
                raise AssertionError(f"accepted writable tables {keyed}")
    finally:
        path.write_bytes(original)
    reject_wasm(folder, receipt, CHANGES[name], "Target.execution")
