"""Rejection controls and runtime cases for a cc_fixed_storage member receipt.

Run python3 tests/fixed_storage.py PATH with a proof folder, a receipt or
the module.json of a full -O2 batch.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_wasm
from recursive_wasm import reject
from trusted import capture, contracts, kernel, layout, syntax

HERE = Path(__file__).resolve().parent
NAME = "cc_fixed_storage"
NO, YES = 1 << 12, 2 << 12

# Same-length edits with the answer and memo writes that each one gives.
# Where a lemma is named, the kernel must also refuse it for the new code.
EDITS = [
    ("negative", "450d00410121020c01", "450d00410021020c01", 0, [], None),
    ("stale false", "200341024621020c01", "200341014621020c01", 1, [], None),
    ("integer", "42005141ff0171", "42005241ff0171", 0, [[0, NO]], None),
    ("pointer", "42005241ff0171", "42005141ff0171", 0, [[4, NO]], None),
    ("fixed array", "420051047f4101", "420151047f4101", 0, [[5, NO]], None),
    ("limited array", "420251047f", "420151047f", 0, [[6, NO]], "StorageArray.split"),
    ("empty limited array", "4200590541000b0b", "4201590541000b0b", 0, [[10, NO]], None),
    # Ask for the type numbered by the count instead of the element.
    ("limited array", "41086a410810fd17410810fd1729030010", "41106a410810fd17410810fd1729030010",
     0, [[3, NO], [6, NO]], None),
    ("variable enum", "428080808008834200510d00", "428080808008834200520d00", 1,
     [[0, YES], [2, YES], [15, YES]], None),
    ("tuple", "420d520d00", "420e520d00", 1, [[13, YES]], None),
    ("struct skips padding", "42808020834200520d00", "42808020834200510d00", 0, [[1, NO], [11, NO]], "StorageTest.skip"),
    # Read on after a false child, or stop after a true one.
    ("struct stops at false", "0c020b200641c000", "0c000b200641c000", 0,
     [[0, YES], [1, NO], [2, YES], [12, NO]], None),
    ("struct stops at false", "ac210a0c000b0b", "ac210a0c010b0b", 1, [[0, YES], [12, YES]], "StorageAdvance.advance"),
    # Both store the wrong memo code and still return the right answer.
    ("integer", "0d00410221040c01", "0d00410121040c01", 1, [[0, NO]], "StorageStore.execute"),
    ("encoded integer", "0b410121040b", "0b410221040b", 0, [[1, YES]], None),
    ("foreign tag", "410021082006410410fd1720083602", "410121082006410410fd1720083602", 1, [[0, YES + 1]], "StorageStore.execute"),
]


def items(nodes, first):
    return list(capture.chain(capture.ReadTable(nodes), first))


def selections(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    functions = body.evidence["functions"]
    entry = functions[0]
    assert entry["function"] == NAME and entry["walk"] == [0, 4] and entry["revision"] == 5
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)

    def block(n, arm="right"):
        return items(nodes, nodes[n[arm]]["first"])

    _, lookup, hit, _, result, kinds, store, answer = block(nodes[root])
    probe = nodes[lookup["right"]]
    fold = entry["fold"]
    direct, target, loop, stop = (nodes[fold[k]] for k in ("direct", "target", "loop", "stop"))
    advance = block(loop)[-1]
    count, = (n for n in nodes.values() if n["kind"] == 21 and ir["tokens"][n["token"]]["text"] == "count")
    # A node has one place in a tree, so an added break needs its own row.
    again = max(nodes) + 1
    nodes[again] = {**stop, "id": again}
    # Without a reason, the change projects and has to fail the later checks.
    changes = [
        (items(nodes, probe["first"])[2], "integer", 14, None),
        (nodes[nodes[hit["left"]]["right"]], "integer", 1, None),
        (items(nodes, store["first"])[2], "integer", 14, None),
        (items(nodes, direct["first"])[1], "symbol", count["symbol"], "invalid table column"),
        (nodes[answer["first"]], "symbol", lookup["symbol"], "name type changed"),
        (direct, "symbol", probe["symbol"], "expected direct function symbol"),
        (target, "symbol", probe["symbol"], "expected direct function symbol"),
        (nodes[nodes[loop["left"]]["right"]], "integer", 1, "signed integer differs from its token"),
        (stop, "symbol", root, "expected a break from the current field loop"),
        (stop, "kind", 35, "expected an assignment and a break on a hit"),
        (advance, "next", again, "expected one recursive field search"),
        (result, "type_id", 5, "implicit let cast"),
    ]
    book = (folder / "Proof.bendtt").read_text()
    tree = (folder / "Capture.bend").read_text()
    kernel.audit_tree(book, tree, functions)
    refused = 0
    for node, key, wrong, reason in changes:
        prior = node[key]
        assert prior != wrong
        node[key] = wrong
        try:
            variant = capture.capture_root(ir, root)
        except ValueError as error:
            assert reason and reason in str(error), (node["id"], key, str(error))
            refused += 1
        else:
            # The change still projects, so it must fit neither the source
            # text nor the tree that the proof is about.
            what = f"{node['id']}.{key}"
            assert reason is None, what
            other = variant.modules()["Capture.bend"]
            assert other != tree, what
            for audit, *args in ((syntax.check_syntax, variant.evidence, variant.checked_rows, sources),
                                 (kernel.audit_tree, book, other, functions)):
                try:
                    audit(*args)
                except ValueError:
                    continue
                raise AssertionError(f"accepted {what} in {audit.__name__}")
        node[key] = prior
    print("Rejected", len(changes), "changes to checked IR,", refused, "without a projection")

    # Change the source under rows that stay as they were.
    module = entry["source"]
    text = sources[module]
    begin = text.index(b"fn cc_fixed_storage(")
    end = text.index(b"\n}", begin)
    for before, after in ((b"type_id, 12)", b"type_id, 14)"), (b"cached == 2", b"cached == 1"),
                          (b"A_FIXED ||", b"A_FIXED &&"), (b"count >= 0", b"count <= 0"),
                          (b"cc_fixed_storage(p, t.element)", b"cc_fixed_storage(p, t.count)"),
                          (b"break;", b"continue;"), (b"field = n.next", b"field = n.first"),
                          (b"if (n.flags & F_PAD) == 0 &&", b"if (n.flags & F_PAD) != 0 &&"),
                          (b"12, res)", b"12, true)")):
        inside = text[begin:end]
        assert inside.count(before) == 1, before
        changed = text[:begin] + inside.replace(before, after) + text[end:]
        try:
            syntax.check_syntax(body.evidence, body.checked_rows, {**sources, module: changed})
        except ValueError:
            continue
        raise AssertionError(f"accepted source {after}")
    print("Rejected nine changes to the storage source")
    return book


def bindings(record, source, code, book):
    target = record["wasm"]
    layout.audit_layout(code, target, source["functions"])
    kernel.audit_inputs(book, record["signature"], source, NAME, target)
    kernel.audit_encoding(book, code, target)
    kernel.audit_links(book, code, target)
    # Every kind of link has its own theorem. None may be dropped.
    for label, why in (("recursion", "back-reference"), ("backedge", "field-loop"), ("direct", "non-loop")):
        reject(why, kernel.audit_links, book.replace(f"Target_3a_{label} :", "other :"), code, target)
    root = target["function_index"]
    assert target["recursive"] and target["calls"].count([root, 2]) == 2


def conditions(folder, source, book):
    rules = json.loads((folder / "contracts.json").read_bytes())

    def audit(changed):
        contracts.parse_contracts(json.dumps(changed).encode(), source).audit(
            book, kernel.contract_nat, kernel.constructor)

    audit(rules)
    count = 0
    # A changed rule has to fail either when it is read or against the proof.
    for at, value in (((1, 2), "nodes"), ((3,), "p"), ((4, 2), 9), ((4, 4), "element"), ((5, 1), "next"), ((5, 2), "first"),
                      ((6, 2), 18), ((7, 1), 6), ((7, 3), 2), ((7, 4), 3), ((7, 5), "element"), ((7, 6), "count"),
                      ((8, 1), 9), ((8, 2), "element"), ((9, 1), 1)):
        changed = copy.deepcopy(rules)
        rule, = (r["requires"] for r in changed if r["function"] == NAME)
        for step in at[:-1]:
            rule = rule[step]
        assert rule[at[-1]] != value
        rule[at[-1]] = value
        try:
            audit(changed)
        except ValueError:
            count += 1
            continue
        raise AssertionError(f"accepted changed storage condition at {at}")
    print("Rejected", count, "changed storage conditions")


def runtime(folder, record, book):
    raw, target = (folder / "Module.wasm").read_bytes(), record["wasm"]
    start, end = target["instruction_offset"], target["end_offset"]
    body, edits, lemmas = raw[start:end], [], {}
    for case, old, new, result, writes, goal in EDITS:
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert body.count(before) == 1 and len(before) == len(after), (case, old)
        changed = raw[:start] + body.replace(before, after) + raw[end:]
        reject("Wasm instructions differ from the BendTT encoding theorem",
               kernel.audit_encoding, book, changed, target)
        edits.append([case, start + body.index(before), old, new, result, writes])
        lemmas.setdefault(goal, []).append((f"{case} {old}", old, new))
    data = dict(index=target["function_index"], digest=kernel.digest(raw), edits=edits)
    subprocess.run(["node", HERE / "fixed_storage.mjs", folder / "Module.wasm"], input=json.dumps(data),
                   text=True, timeout=120, check=True)
    for goal, variants in lemmas.items():
        if goal is not None:
            reject_wasm(folder, record, variants, goal=goal, isolated=True)


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_bytes())["functions"]
        member, = (f for f in members if f["function"] == NAME)
        folder /= f"function-{member['root']}"
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == NAME and record["verdict"] == kernel.VERDICT
    assert record["wasm"]["optimization"] == 2
    source = json.loads((folder / "capture.json").read_bytes())
    capture.replay_rows(folder)
    book = selections(folder)
    bindings(record, source, (folder / "Module.wasm").read_bytes(), book)
    conditions(folder, source, book)
    runtime(folder, record, book)


if __name__ == "__main__":
    check(sys.argv[1])
