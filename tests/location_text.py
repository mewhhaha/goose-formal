"""Compare format_token_location with its Wasm and reject changed bodies.

Every changed instruction gives other output in Node, and the proof must
fail at the named lemma.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel, layout

# Lemma, label, original bytes and changed bytes.
CHANGES = []


def audited(folder, record):
    """The audits derive the runner, the bound of the loop and the views themselves."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()
    module = (folder / "Module.wasm").read_bytes()

    def audit(change=lambda source, receipt: None):
        source, receipt = json.loads(raw), copy.deepcopy(record)
        change(source, receipt)
        signature, target = receipt["signature"], receipt["wasm"]
        kernel.audit_inputs(proof, signature, source, record["function"], target)
        layout.audit_layout(module, target, source["functions"])
        kernel.exact_checks(proof, signature, target, None, None)

    def writers(source, receipt):
        return source["functions"][0]["writer"], receipt["signature"]["writer"]

    def everywhere(change):
        return lambda s, r: [change(writer) for writer in writers(s, r)]

    audit()
    changes = {
        "a loop without a bound": everywhere(lambda w: w.pop("turns")),
        "the bound of another field": everywhere(lambda w: w.update(turns=2)),
        "the bound of an unread field": everywhere(lambda w: w.update(turns=1)),
        "a source without a bound": lambda s, r: s["functions"][0]["writer"].pop("turns"),
        "a signature without a bound": lambda s, r: r["signature"]["writer"].pop("turns"),
        "a frame for scratch bytes": everywhere(lambda w: w.update(frames=True)),
        "less room": lambda s, r: r["wasm"].update(spare_bytes=r["wasm"]["spare_bytes"] - 1),
        "no room for the path": lambda s, r: r["wasm"].update(spare_lengths=[]),
        "a missing view": lambda s, r: r["wasm"]["static_views"].pop(),
        "another static byte": lambda s, r: r["wasm"]["static_views"][0]["bytes"].__setitem__(0, 61),
    }
    for label, change in changes.items():
        try:
            audit(change)
        except (ValueError, KeyError):
            continue
        raise AssertionError(f"accepted {label}")
    print(f"Rejected {len(changes)} changed declarations of the output argument")


def shapes(folder):
    """Both extractors accept this shape of a counter loop and no other."""
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = [n for n in nodes.values() if n["kind"] == 29]
    span, item = nodes[loop["left"]], nodes[loop["first"]]
    choice, = [n for n in nodes.values() if n["kind"] == 27 and nodes[n["left"]]["integer"] == 37 and n["third"] >= 0
               and nodes[nodes[n["right"]]["first"]]["kind"] == 36]
    line, column = nodes[nodes[choice["right"]]["first"]], nodes[nodes[choice["third"]]["first"]]
    part, = [n for n in nodes.values() if n["kind"] == 23]
    reject_ir(ir, root, [
        (loop, "coerced_type", 5), (loop, "first", -1), (span, "integer", 18), (span, "type_id", 4),
        (item, "type_id", 4), (item, "next", nodes[line["left"]]["id"]), (choice, "third", -1), (choice, "type_id", 5),
        (nodes[line["left"]], "symbol", nodes[column["left"]]["symbol"]), (line, "kind", 20),
        (part, "type_id", 5), (part, "third", -1),
    ])


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    target = record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    changes = []
    for _, label, old, new in CHANGES:
        assert body.count(bytes.fromhex(old)) == 1, label
        changes.append((label, body.index(bytes.fromhex(old)), new))
    audited(folder, record)
    shapes(folder)
    subprocess.run(["node", HERE / "location_text.mjs", str(index), str(start), json.dumps(changes)], input=data, check=True)
    for goal in dict.fromkeys(change[0] for change in CHANGES):
        reject_wasm(folder, record, [change[1:] for change in CHANGES if change[0] == goal], goal=goal, isolated=True)


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
