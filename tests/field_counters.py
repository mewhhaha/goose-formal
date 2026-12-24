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

# A cached query on another record selects one of two such writers.
QUERIED = [
    ("ask about the value", "2000200310ee15", "2000200210ee15", "ArrayRefQuery.linked"),
    ("print the value first", "20052106", "20022106", "ArrayRefRun.stage2"),
    ("refer to the new reference", "20022107", "20052107", "ArrayRefRun.stage4"),
    ("return the value", "200521040c01", "200221040c01", "ArrayRefRun.stage6"),
    ("look for the type", "2001200210b714", "2001200310b714", "ArrayRefMachine.split"),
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
        (saved, "type_id", 1),
        (nodes[step["left"]], "symbol", out["symbol"]), (nodes[saved["right"]], "symbol", out["symbol"]),
        (nodes[ret["first"]], "symbol", nodes[out["left"]]["symbol"]), (ret, "first", -1),
        (second, "next", -1), (nodes[second["first"]], "symbol", nodes[step["left"]]["symbol"]),
    ])
    refuse_shorter(folder, ir, root, original, saved, first, "a counter without its step")
    # Without its appends this is an ordinary writer of one record, which the
    # capture knows too. It has to fit neither the text nor the proved tree.
    step["next"], prior = ret["id"], step["next"]
    variant = refuse_variant(folder, ir, root, original, "a counter without its appends")
    assert "emission" not in variant.evidence["functions"][0]
    step["next"] = prior


def fresh(nodes, node, **changes):
    """Copy one node, because a second parent alone would already be refused."""
    new = max(nodes) + 1
    nodes[new] = {**node, "id": new, **changes}
    return new


def refuse_shorter(folder, ir, root, original, node, after, label):
    """Leave out the statements between two others. The rest can be a valid writer of another shape."""
    prior, node["next"] = node["next"], after["id"]
    refuse_either(folder, ir, root, original, label)
    node["next"] = prior


def refuse_either(folder, ir, root, original, label):
    """Refuse a changed program in the capture, or else by its text and by the proved tree."""
    try:
        capture.capture_root(ir, root)
    except ValueError as error:
        print(f"The capture refuses {label}: {error}")
    else:
        refuse_variant(folder, ir, root, original, label)


def refuse_variant(folder, ir, root, original, label):
    """Refuse a changed program that the capture can read, by its text and by the proved tree."""
    variant = capture.capture_root(ir, root)
    texts = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    book = (folder / "Proof.bendtt").read_text()
    functions = original.evidence["functions"]
    for audit, *args in ((syntax.check_syntax, variant.evidence, variant.checked_rows, texts),
                         (kernel.audit_tree, book, variant.modules()["Capture.bend"], functions)):
        try:
            audit(*args)
        except ValueError as error:
            print(f"{audit.__name__} refuses {label}: {error}")
            continue
        raise AssertionError(f"accepted {label} in {audit.__name__}")
    # The same two checks accept the original, so the change is what they refuse.
    kernel.audit_tree(book, original.modules()["Capture.bend"], functions)
    return variant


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
        (found, "type_id", 1), (found, "next", first["id"]), (guard, "next", first["id"]), (guard, "right", -1), (test, "integer", 60), (nodes[test["left"]], "symbol", ref["symbol"]),
        (nodes[leave["first"]], "symbol", ref["symbol"]), (leave, "first", -1),
        (search, "symbol", start["symbol"]), (start, "symbol", search["symbol"]), (start, "type_id", 1),
        (start, "coerced_type", 4), (start, "first", fresh(nodes, nodes[nodes[search["first"]]["next"]])),
        (third, "next", -1), (out, "integer", 24), (ret, "first", -1),
    ])
    # The rule for one statement at a time can read such programs, and then the comparisons have to refuse them.
    other = nodes[nodes[search["first"]]["next"]]["symbol"]
    for node, key, wrong, label in (
        (guard, "third", fresh(nodes, arm, first=-1), "an empty else"),
        (nodes[ret["first"]], "symbol", other, "another number as the answer"),
    ):
        prior, node[key] = node[key], wrong
        refuse_either(folder, ir, root, original, label)
        node[key] = prior
    refuse_shorter(folder, ir, root, original, ref, ret, "a new number without its text")


def queried_sources(folder):
    """The query, both arms, and the arguments of every call."""
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    assert original.evidence["functions"][0]["emission"].keys() == {"allocates", "record", "sequence", "counted", "search", "code"}
    choice = nodes[nodes[nodes[root]["right"]]["first"]]
    query, arm, other = nodes[choice["left"]], nodes[choice["right"]], nodes[choice["next"]]
    ref = nodes[arm["first"]]
    fixed = nodes[ref["next"]]
    first = nodes[fixed["next"]]
    second = nodes[first["next"]]
    third = nodes[second["next"]]
    ret = nodes[third["next"]]
    call = nodes[other["first"]]
    program = nodes[query["first"]]
    kind = nodes[program["next"]]
    record = nodes[call["first"]]
    value = nodes[record["next"]]
    out = nodes[nodes[first["first"]]["left"]]
    reject_ir(ir, root, [
        (choice, "next", -1), (choice, "right", -1), (choice, "third", fresh(nodes, arm, first=-1)), (choice, "left", kind["id"]),
        (query, "symbol", call["symbol"]), (call, "symbol", query["symbol"]), (query, "type_id", 5),
        (program, "symbol", record["symbol"]), (record, "symbol", program["symbol"]),
        (ref, "type_id", 1), (third, "next", -1),
        (nodes[ref["right"]], "symbol", call["symbol"]), (nodes[fixed["first"]], "symbol", program["symbol"]),
        (nodes[nodes[fixed["first"]]["next"]], "symbol", program["symbol"]), (out, "integer", 24),
        (nodes[ret["first"]], "symbol", record["symbol"]), (ret, "first", -1), (other, "first", -1), (value, "next", fresh(nodes, kind)),
    ])
    # Only the counter and the digits in a local array may change beside the
    # cache. A store through a local slice could reach a table.
    evidence = json.loads((folder / "capture.json").read_bytes())
    texts = json.loads((folder / "receipt.json").read_bytes())["assumptions"]
    emission, cache = evidence["functions"][0]["emission"], evidence["functions"][0]["revision"]
    text, = [t for t in texts if t.startswith("The two records are exclusive.")]
    for part in ("pairwise disjoint, within each record and between the two",
                 f"In the first record only the table in field {cache} is writable",
                 f"the number in field {emission['counted']} and the bytes in field {emission['code']} are writable",
                 "pairs the answer with both complete projected records", "The table length is unchanged"):
        assert part in text, part
    assert not any(wrong in t for t in texts for wrong in ("complete projected receiver", "Only field"))
    rows = {n["id"]: n for n in evidence["nodes"]}
    beside = kernel.writer_stores(evidence, rows)
    digits, = [n for n in beside if rows[rows[n]["left"]]["kind"] == 22]
    array = rows[rows[rows[digits]["left"]]["left"]]["symbol"]
    local, = [n for n in rows.values() if n["kind"] == 10 and n["symbol"] == array]
    rows[local["right"]] = {**rows[local["right"]], "kind": 23}
    assert kernel.writer_stores(evidence, rows) == beside - {digits} and len(beside) == 3
    # An arm with fewer updates is another caller that the capture can read.
    refuse_shorter(folder, ir, root, original, ref, first, "an arm without its assignment")
    refuse_shorter(folder, ir, root, original, fixed, ret, "an arm without its appends")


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
    if "record" in emission:
        # The count, the text and the table belong to the second record.
        changes = [dict(record=None), dict(record=0), dict(record=2), dict(record=True)]
    else:
        changes = [dict(record=0), dict(record=1)]
    changes += [dict(counted=None), dict(counted=code), dict(counted=counted + 1), dict(counted=True),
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
    script, alter, cases = {
        "cc_temporary_ref": ("search", searched_sources, SEARCHED),
        "cc_array_value_ref": ("query", queried_sources, QUERIED),
    }.get(record["function"], ("field", sources, [(*case, "BACKEND.ran") for case in CHANGES]))
    changed = []
    for label, old, new, _ in cases:
        assert code.count(bytes.fromhex(old)) == 1, label
        changed.append((label, code.index(bytes.fromhex(old)), new))
    names = {c["name"]: c["function_index"] for c in target["callees"]}
    asked = [str(names["cc_image_type"])] if script == "query" else []
    subprocess.run(["node", HERE / f"{script}_counters.mjs", record["function"], str(target["function_index"]),
                    str(start), *asked, json.dumps(changed)], input=data, check=True)
    alter(folder)
    signature(folder, record)
    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "1"))) as pool:
        list(pool.map(lambda case: reject_wasm(folder, record, [case[:3]], goal=case[3], isolated=True), cases))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
