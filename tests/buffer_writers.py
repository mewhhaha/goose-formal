"""Compare the writers that append a name and a number with their Wasm.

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
from changes import reject_wasm
from trusted import kernel, layout

# Label, original bytes and changed bytes.
CHANGES = {
    "cc_id": [
        ("copy count", "2009a72004fc0a0000", "2009a72005fc0a0000"),
        ("stored end", "20062008360200", "20062007360200"),
        ("stored length", "20032005360204", "20032004360204"),
        ("number", "200020021095", "200042001095"),
    ],
    "cc_type": [
        ("label address", "429ac4858030", "429bc4858030"),
        ("label length", "429ac4858030", "429ac4858020"),
        ("stored end", "20062008360200", "20062007360200"),
        ("stored length", "20032005360204", "20032004360204"),
        ("number", "2001210a", "4200210a"),
    ],
    "cc_undef": [
        ("directive address", "42a8d38580f000", "42a9d38580f000"),
        ("directive length", "42a8d38580f000", "42a8d38580e000"),
        ("copied name", "2008200aa72005fc0a0000", "2008200aa72006fc0a0000"),
        ("stored length", "20042006360204", "20042005360204"),
        ("number", "2002210b", "4200210b"),
        ("line break", "42fcca818010", "42fdca818010"),
    ],
    "cc_fixed": [
        ("first text", "42bdd28580f001", "42bed28580f001"),
        ("first type", "200021062001210d", "200021062003210d"),
        ("flag", "2005450d00", "4100450d00"),
        ("second type", "200021052001210d", "200021052003210d"),
        ("length of a constant", "4299d385808001", "4299d38580f000"),
        ("last number", "2005200e1095140b2000210542a1d38580f000", "200542001095140b2000210542a1d38580f000"),
        ("line break", "42a1d38580f000", "42a1d38580e000"),
    ],
}
CASES = tuple(CHANGES)


def audited(folder, record):
    """The audits derive the runner, the room and the views themselves."""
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

    def plain(source, receipt):
        for writer in (source["functions"][0]["writer"], receipt["signature"]["writer"]):
            del writer["deferred"]

    audit()
    changes = {
        "an ordinary writer": plain,
        "an ordinary source": lambda s, r: s["functions"][0]["writer"].pop("deferred"),
        "an ordinary signature": lambda s, r: r["signature"]["writer"].pop("deferred"),
        "a fixed writer": lambda s, r: r["signature"]["writer"].update(fixed=True),
        "less room": lambda s, r: r["wasm"].update(spare_bytes=r["wasm"]["spare_bytes"] - 1),
        "negative room": lambda s, r: r["wasm"].update(spare_bytes=-1),
        "a growing buffer": lambda s, r: s["functions"][0]["writer"].update(growth=1),
    }
    lengths, views = record["wasm"].get("spare_lengths"), record["wasm"].get("static_views")
    if lengths:
        changes["no room for the name"] = lambda s, r: r["wasm"].update(spare_lengths=[])
        changes["a name counted twice"] = lambda s, r: r["wasm"].update(spare_lengths=lengths * 2)
    if views:
        changes["a missing view"] = lambda s, r: r["wasm"]["static_views"].pop()
        changes["another static byte"] = lambda s, r: r["wasm"]["static_views"][0]["bytes"].__setitem__(0, 36)
    for label, change in changes.items():
        try:
            audit(change)
        except ValueError:
            continue
        raise AssertionError(f"accepted {label}")
    print(f"Rejected {len(changes)} changed declarations of the output argument")


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    name, target = record["function"], record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    changes = []
    for label, old, new in CHANGES[name]:
        assert body.count(bytes.fromhex(old)) == 1, label
        changes.append((label, body.index(bytes.fromhex(old)), new))
    audited(folder, record)
    subprocess.run(["node", HERE / "buffer_writers.mjs", name, str(index), str(start), json.dumps(changes)],
                   input=data, check=True)
    jobs = int(os.environ.get("GOOXEDO_JOBS", "1"))
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(lambda i: reject_wasm(folder, record, CHANGES[name][i::jobs], goal="BACKEND.ran", isolated=True),
                      range(min(jobs, len(changes)))))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
