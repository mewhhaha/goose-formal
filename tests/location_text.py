"""Compare format_token_location with its Wasm and reject changed bodies.

Every changed instruction gives other output in Node, and the proof must
fail at the named lemma.
"""
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel, layout
from trusted.contracts import read_contracts

# Lemma, label, original bytes and changed bytes.
CHANGES = [
    ("LocationLoop.turn", "another newline byte", "2d0000410a46", "2d0000410b46"),
    ("LocationLoop.turn", "lines counted twice", "200c42017c210c", "200c42027c210c"),
    ("LocationLoop.turn", "columns counted twice", "200d42017c210d", "200d42027c210d"),
    ("LocationLoop.turn", "a column that starts at two", "4201210d0c01", "4202210d0c01"),
    ("LocationLoop.turn", "a loop that stops one byte late", "200e200f590d01", "200e200f550d01"),
    ("LocationRest.prepares", "the path's length as the start of the text", "41106a410810fd17", "41086a410810fd17"),
    ("LocationPath.copies", "a negative path", "200e200d7d", "200d200e7d"),
    ("LocationLine.colon", "a semicolon after the path", "0b0b2002411810fd172104413a", "0b0b2002411810fd172104413b"),
    ("LocationDigits.body", "digits that start at one",
     "41306a3a0000200c420a80220c50450d000b20060440200741016b2207412d3a00000b200520076b2105200420072005"
     "41f10510fe172002",
     "41316a3a0000200c420a80220c50450d000b20060440200741016b2207412d3a00000b200520076b2105200420072005"
     "41f10510fe172002"),
    ("LocationWrite.back", "the line in place of the column", "200d210c", "200c210c"),
    ("LocationCases.asks", "an unknown first token", "2001420053", "2001420057"),
    ("LocationCases.asks", "another text for an unknown token", "42c18c82809001", "42c28c82809001"),
    ("LocationCases.unplaced", "another text for a token without a file", "42bfd981808001", "42c0d981808001"),
]


def audited(folder, record):
    """The audits derive the runner, the bound of the loop and the views themselves."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()
    module = (folder / "Module.wasm").read_bytes()
    conditions = read_contracts(folder / "contracts.json", json.loads(raw))

    def audit(change=lambda source, receipt: None):
        source, receipt = json.loads(raw), copy.deepcopy(record)
        change(source, receipt)
        signature, target = receipt["signature"], receipt["wasm"]
        kernel.audit_inputs(proof, signature, source, record["function"], target)
        layout.audit_layout(module, target, source["functions"])
        kernel.exact_checks(proof, signature, target, conditions, None)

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
    goals = dict.fromkeys(change[0] for change in CHANGES)
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "1"))) as pool:
        list(pool.map(lambda goal: reject_wasm(folder, record, [change[1:] for change in CHANGES if change[0] == goal],
                                               goal=goal, isolated=True), goals))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
