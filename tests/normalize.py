"""A writer whose helper formats numbers in a scratch array: changed evidence and code."""
import copy
import json
from pathlib import Path
import subprocess

from changes import reject_wasm
from record_output import rejected
from trusted import kernel

# The proof follows one path at a time. The first path that reaches a
# changed instruction has to fail.
CASES = {
    "boolean": [
        ("Boolean kind", "2003420251450d00", "2003420351450d00"),
        ("Boolean opcode", "0d002001210842c5001a02402008411810fd17210841c500", "0d002001210842c5001a02402008411810fd17210841c600"),
    ],
    "other": [("integer kind", "2004420352450d00", "2004420252450d00")],
    "wide": [
        ("width column", "41106a410810fd17", "41186a410810fd17"),
        ("row stride", "2002a741b4016c", "2002a741b5016c"),
        ("byte width", "20034208520d00", "20034207520d00"),
        ("short width", "20034210520d00", "20034211520d00"),
    ],
    "signed_byte": [("signed byte opcode", "210841c0012109", "210841c1012109")],
    "unsigned_byte": [("byte mask", "41c10041ff01ac", "41c10041fe01ac")],
    "signed_short": [("signed short opcode", "210841c1012109", "210841c0012109")],
    "unsigned_short": [("short mask", "41c10041ffff03ac", "41c10041fffe03ac")],
}


def evidence(folder):
    data = json.loads((folder / "capture.json").read_bytes())
    assert kernel.audit_output(data, data["functions"][0]) == 1
    nodes = {n["id"]: n for n in data["nodes"]}
    place, = (i for i, f in enumerate(data["functions"]) if "offset_ref" in f)
    helper = data["functions"][place]
    first, second, third = kernel.siblings(nodes[helper["root"]]["first"], nodes)
    call, = (n for n in data["nodes"] if n["kind"] == 20 and n["symbol"] == nodes[helper["root"]]["symbol"])
    array, offset, value = kernel.siblings(call["first"], nodes)
    store = next(n for n in data["nodes"] if n["kind"] == 36 and nodes[n["left"]]["kind"] == 22
                 and nodes[nodes[n["left"]]["left"]]["symbol"] == first["symbol"])
    local = next(n for n in data["nodes"] if n["kind"] == 10 and n["symbol"] == nodes[offset["left"]]["symbol"])
    append = next(n for n in data["nodes"] if n["kind"] == 20 and n["type_id"] == 0 and n["id"] != call["id"])
    table = nodes[data["functions"][0]["root"]]["first"]

    def change(item, **new):
        return lambda d, f, n: n[item["id"]].update(new)

    edits = [
        ("missing frames", lambda d, f, n: f["writer"].pop("frames")),
        ("false frames", lambda d, f, n: f["writer"].update(frames=False)),
        ("frames as a number", lambda d, f, n: f["writer"].update(frames=1)),
        ("no scratch array", lambda d, f, n: [g.get("writer", {}).pop("scratch_blocks", None) for g in d["functions"]]),
        ("helper result", lambda d, f, n: d["functions"][place]["results"].append(5)),
        ("helper order", lambda d, f, n: d["functions"][place]["params"].reverse()),
        ("helper evidence", lambda d, f, n: d["functions"][place].update(stores=[0])),
        ("scalar offset", lambda d, f, n: d["functions"][place].update(offset_ref=5)),
        ("byte slice", lambda d, f, n: d["functions"][place].update(slice_id=6)),
        ("record as array", change(array, symbol=nodes[table]["symbol"])),
        ("parameter as offset", change(nodes[offset["left"]], symbol=value["symbol"])),
        ("offset by value", change(offset, kind=17)),
        ("stored parameter", change(nodes[nodes[store["left"]]["left"]], symbol=third["symbol"])),
        ("stored value", change(nodes[store["left"]], kind=17, symbol=third["symbol"])),
        ("no call", change(call, symbol=-9)),
        ("offset type", change(local, type_id=helper["offset_ref"])),
        ("append target", change(nodes[append["first"]], symbol=nodes[table]["symbol"])),
    ]
    for label, edit in edits:
        other = copy.deepcopy(data)
        edit(other, other["functions"][0], {n["id"]: n for n in other["nodes"]})
        rejected(lambda: kernel.audit_output(other, other["functions"][0]), label)
    print("Rejected", len(edits), "changes to the scratch array evidence")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    evidence(folder)
    for goal, cases in CASES.items():
        reject_wasm(folder, record, cases, goal)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder / "Module.wasm",
                    str(record["wasm"]["function_index"])], check=True)
