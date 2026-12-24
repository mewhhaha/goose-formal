"""Reject changed instructions in the writers that append through CcBody.out.

Every case is still a valid module. It gives other output in Node, and the
proof must fail at the named lemma.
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
from changes import reject_wasm
from trusted import kernel

# Every append and every call loads the output field like this.
OUT = "200041e40110fd17410410fd17410410fd17280200"

# Label, original bytes and changed bytes, by the lemma that must fail.
CHANGES = {
    "cc_region_argument": {
        "BACKEND.ran": [
            ("output field", "2802002102", "2802042102"),
            ("literal address", "42c3bf8580f000", "42c4bf8580f000"),
            ("literal length", "42c3bf8580f000", "42c3bf8580e000"),
            ("copy count", "2003fc0a0000", "2004fc0a0000"),
            ("stored end", "20052007360200", "20052006360200"),
            ("stored length", "20022004360204", "20022003360204"),
            ("number", "2001109514", "2009109514"),
        ],
    },
    "cc_set": {
        "BACKEND.ran": [
            ("literal address", "42eebf858030", "42efbf858030"),
            ("literal length", "42eebf858030", "42eebf858020"),
            ("copy count", "2004fc0a0000", "2005fc0a0000"),
            ("equals sign", "42c2c4858010", "42c3c4858010"),
            ("stored end", "20052007360200", "20052006360200"),
        ],
    },
    "cc_restore": {
        "BACKEND.ran": [
            ("live field", "0240200041e40110fd17412a", "0240200041e40110fd17412b"),
            ("live test", "2001550d00", "2001590d00"),
            ("first literal", "42f1bf8580", "42f2bf8580"),
            ("mark", "2001109514" + OUT + "2102428ac0", "2009109514" + OUT + "2102428ac0"),
            ("difference", "20017d109514", "20017c109514"),
        ],
    },
    "cc_emit_local_field_store": {
        "BACKEND.member_ran": [
            ("packed test", "41ff0171", "41fe0171"),
            ("object", "450d00" + OUT + "21072001210e2002210f", "450d00" + OUT + "21072001210e2004210f"),
            ("field", "210e2004210f", "210e2005210f"),
            ("value name", "42c2c48580", "42c3c48580"),
        ],
        "BACKEND.copied_ran": [
            ("offset test", "20054200570d00", "20054200530d00"),
            ("offset", "2005109514", "2006109514"),
            ("copy text", "42b8af8680", "42b9af8680"),
            ("size text", "42d0af8680", "42d1af8680"),
        ],
    },
}
CASES = tuple(CHANGES)


def outputs(name, folder, target):
    data = (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    changes = []
    for cases in CHANGES[name].values():
        for label, old, new in cases:
            assert body.count(bytes.fromhex(old)) == 1, label
            changes.append((label, body.index(bytes.fromhex(old)), new))
    subprocess.run(["node", HERE / "field_writers.mjs", name, str(index), str(start), json.dumps(changes)],
                   input=data, check=True)


def audited(folder, record):
    """The audit derives the lent field and its reservation from the declaration."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None, text=proof):
        source, target = json.loads(raw), copy.deepcopy(record["wasm"])
        if change:
            change(source["functions"][0], target)
        kernel.audit_inputs(text, record["signature"], source, record["function"], target)

    def rejected(label, *args):
        try:
            audit(*args)
        except (ValueError, KeyError, IndexError):
            return
        raise AssertionError(f"accepted {label}")

    audit()
    entry = json.loads(raw)["functions"][0]
    code, params = entry["emission"]["code"], len(entry["params"])
    fields = [f["ordinal"] for f in entry["projected"]["observed"]]
    changes = [("another output field", lambda f, t: f["emission"].update(code=code + 1)),
               ("an allocation", lambda f, t: f["emission"].update(allocates=True)),
               ("an extra role", lambda f, t: f["emission"].update(events=code)),
               ("a parameter as the threaded field", lambda f, t: f["emission"].update(sequence=params - 1)),
               ("a Boolean slot", lambda f, t: f["emission"].update(sequence=True)),
               ("a second output field", lambda f, t: f["projected"]["observed"].append(
                   next(x for x in f["projected"]["observed"] if x["ordinal"] == code))),
               ("an appended row", lambda f, t: next(
                   x for x in f["projected"]["observed"] if x["ordinal"] == code)["table"].update(append=True))]
    for value in (-1, 8192, True, None):
        changes.append((f"{value} spare bytes", lambda f, t, value=value: t.update(spare_bytes=value)))
    for value in ([0], [len(fields) - 1], [99], [True]):
        changes.append((f"spare lengths {value}", lambda f, t, value=value: t.update(spare_lengths=value)))
    for key in ("reserved_row_bytes", "reserved_local_bytes", "static_data"):
        changes.append((key, lambda f, t, key=key: t.update({key: 8})))
    for label, change in changes:
        rejected(label, change)
    # Every i64 field and argument has to reach the machine as its 64-bit
    # pattern. The kernel compares the model's own terms by itself.
    word, plain = "(Semantics_3a_word64 x", "(Semantics_3a_word x"
    start = proof.index("\nCapture_3a_inputs :")
    stop = proof.index("\n\n", start)
    found = [i for i in range(start, stop) if proof.startswith(word, i)]
    assert found
    for i in found:
        rejected("a signed operand", None, proof[:i] + plain + proof[i + len(word):])
    print(f"Rejected {len(changes)} changed declarations of the output field")


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    audited(folder, record)
    outputs(name, folder, record["wasm"])
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "1"))) as pool:
        list(pool.map(lambda item: reject_wasm(folder, record, item[1], goal=item[0], isolated=True),
                      CHANGES[name].items()))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
