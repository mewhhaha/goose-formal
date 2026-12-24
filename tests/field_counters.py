"""Run and change the writers that count up a serial number, append text and return the old number."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel, syntax

# Label, original bytes and changed bytes. Every change gives another
# result or another record in Node, and the proof must refuse it too.
CHANGES = [
    ("count up by two", "42017c", "42027c"),
    ("count another field", "41196a410810fd172206", "411a6a410810fd172206"),
    ("return the cursor", "200221010c000b", "200421010c000b"),
]

# This writer first searches a table, and counts up only after a miss.
# Each change names the lemma that must refuse it.
SEARCHED = [
    ("start at the second row", "420021062005", "420121062005", "SearchCounterCall.opened"),
    ("return the key", "41086a410810fd1741", "41006a410810fd1741", "SearchCounterCall.step"),
    ("refuse address zero", "20034200530d00", "20034200570d00", "SearchCounterRun.tested"),
    ("return the value", "200321020c000b2008", "200421020c000b2008", "SearchCounterRun.stage5"),
    ("print the reference twice", "20012105", "20032105", "SearchCounterRun.stage3"),
]


def sources(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    assert original.evidence["functions"][0]["emission"].keys() == {"allocates", "sequence", "counted", "code"}
    saved = nodes[nodes[nodes[root]["right"]]["first"]]
    step = nodes[saved["next"]]
    first = nodes[step["next"]]
    second = nodes[first["next"]]
    ret = nodes[second["next"]]
    out = nodes[first["first"]]
    reject_ir(ir, root, [
        (saved, "type_id", 1), (saved, "next", first["id"]),
        (nodes[step["left"]], "symbol", out["symbol"]), (nodes[saved["right"]], "symbol", out["symbol"]),
        (nodes[ret["first"]], "symbol", nodes[out["left"]]["symbol"]), (ret, "first", -1),
        (second, "next", -1), (nodes[second["first"]], "symbol", nodes[step["left"]]["symbol"]),
    ])
    # Without its appends this is an ordinary writer of one record, which the
    # capture knows too. It has to fit neither the text nor the proved tree.
    prior, step["next"] = step["next"], ret["id"]
    variant = capture.capture_root(ir, root)
    assert "emission" not in variant.evidence["functions"][0]
    texts = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    tree = variant.modules()["Capture.bend"]
    book = (folder / "Proof.bendtt").read_text()
    functions = original.evidence["functions"]
    for audit, *args in ((syntax.check_syntax, variant.evidence, variant.checked_rows, texts),
                         (kernel.audit_tree, book, tree, functions)):
        try:
            audit(*args)
        except ValueError as error:
            print(f"{audit.__name__} refuses a counter without its appends: {error}")
            continue
        raise AssertionError(f"accepted a counter without its appends in {audit.__name__}")
    # The same two checks accept the original, so the change is what they refuse.
    step["next"] = prior
    syntax.check_syntax(original.evidence, original.checked_rows, texts)
    kernel.audit_tree(book, original.modules()["Capture.bend"], functions)


def searched_sources(folder):
    """The search, its test and early return, and every action after a miss."""
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    assert original.evidence["functions"][0]["emission"].keys() == {"allocates", "sequence", "counted", "search", "code"}
    found = nodes[nodes[nodes[root]["right"]]["first"]]
    guard = nodes[found["next"]]
    test, arm = nodes[guard["left"]], nodes[guard["right"]]
    leave = nodes[arm["first"]]
    ref = nodes[guard["next"]]
    first = nodes[ref["next"]]
    second = nodes[first["next"]]
    third = nodes[second["next"]]
    ret = nodes[third["next"]]
    search, start = nodes[found["right"]], nodes[ref["right"]]
    out = nodes[nodes[first["first"]]["left"]]
    reject_ir(ir, root, [
        (found, "type_id", 1), (found, "next", first["id"]), (guard, "next", first["id"]), (guard, "right", -1),
        (guard, "third", guard["right"]), (test, "integer", 60), (nodes[test["left"]], "symbol", ref["symbol"]),
        (nodes[leave["first"]], "symbol", ref["symbol"]), (leave, "first", -1),
        (search, "symbol", start["symbol"]), (start, "symbol", search["symbol"]), (start, "type_id", 1),
        (start, "coerced_type", 4), (start, "first", nodes[search["first"]]["next"]),
        (ref, "next", ret["id"]), (third, "next", -1), (out, "integer", 24),
        (nodes[ret["first"]], "symbol", nodes[nodes[search["first"]]["next"]]["symbol"]), (ret, "first", -1),
    ])


def signature(folder, receipt):
    """The kernel derives the counted field and the appended field again from the declaration."""
    raw = (folder / "capture.json").read_bytes()
    text = (folder / "Proof.bendtt").read_text()

    def audit(**changes):
        evidence, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        emission = evidence["functions"][0]["emission"]
        for key, value in changes.items():
            if value is None:
                del emission[key]
            else:
                emission[key] = value
        sig["emission"] = emission
        kernel.audit_inputs(text, sig, evidence, receipt["function"], receipt["wasm"])

    audit()
    emission = json.loads(raw)["functions"][0]["emission"]
    counted, code, search = emission["counted"], emission["code"], emission.get("search")
    changes = [dict(counted=None), dict(counted=code), dict(counted=counted + 1), dict(counted=True),
               dict(code=counted), dict(code=code + 1), dict(allocates=True), dict(sequence=-1)]
    if search is None:
        changes += [dict(search=code), dict(search=counted)]
    else:
        changes += [dict(search=None), dict(search=code), dict(search=counted), dict(search=search + 1), dict(search=True)]
    for change in changes:
        try:
            audit(**change)
        except (ValueError, KeyError):
            pass
        else:
            raise AssertionError(f"accepted {change}")
    print("Rejected", len(changes), "changes to the counted writer")


def machine():
    """The machine refuses bodies whose record, length or frame goes stale."""
    with tempfile.TemporaryDirectory() as folder:
        for path in (*(HERE.parent / "src").glob("*.bend"), HERE / "CountedStores.bend"):
            shutil.copy(path, folder)
        subprocess.run(["bend", "CountedStores.bend", "--verdict"], check=True, cwd=folder)


def check(folder):
    folder = Path(folder)
    machine()
    record = json.loads((folder / "receipt.json").read_bytes())
    target = record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    start = target["instruction_offset"]
    code = data[start:target["end_offset"]]
    searched = record["function"] == "cc_temporary_ref"
    cases = SEARCHED if searched else [(*case, "BACKEND.ran") for case in CHANGES]
    changed = []
    for label, old, new, _ in cases:
        assert code.count(bytes.fromhex(old)) == 1, label
        changed.append((label, code.index(bytes.fromhex(old)), new))
    subprocess.run(["node", HERE / f"{'search' if searched else 'field'}_counters.mjs", record["function"], str(target["function_index"]),
                    str(start), json.dumps(changed)], input=data, check=True)
    (searched_sources if searched else sources)(folder)
    signature(folder, record)
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "1"))) as pool:
        list(pool.map(lambda case: reject_wasm(folder, record, [case[:3]], goal=case[3], isolated=True), cases))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
