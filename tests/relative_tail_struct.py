"""Rejection controls and runtime cases for a cc_relative_tail_struct receipt.

Run python3 tests/relative_tail_struct.py PATH with a proof folder, a
receipt or the module.json of a full -O2 batch.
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
NAME = "cc_relative_tail_struct"

QUERIES = [("cc_size_class", 1), ("cc_fixed_storage", 2), ("cc_region_width", 3), ("cc_image_fields", 2),
           ("cc_relative_fields", 2)]

# Same-length edits with the answer and memo writes that each one gives. No
# list means the writes of the original body. Where a lemma is named, the
# kernel must also refuse it for the new code.
EDITS = [
    ("negative", "450d0041002102", "450d0041012102", 1, None, None),
    ("stale false", "4102462102", "4101462102", 1, None, None),
    ("enum", "4208520d00", "4209520d00", 1, [[0, 1040], [3, 3], [8, 1058821, 8, 0], [29, 33556483]], None),
    ("holder", "4208520d00", "4209520d00", 0, [[13, 16777216]], None),
    # Drop the answer to the root check.
    ("root", "1091010d00", "1091011a01", 1, [[0, 1040], [3, 3], [8, 1058821, 8, 0], [24, 33556483]], None),
    ("holder", "4202520d00", "4201520d00", 0, [[0, 1], [3, 3], [8, 1], [13, 16777219]], None),
    ("holder", "420351047f", "420251047f", 0, [[0, 1], [3, 16777219], [8, 1], [13, 16777219]], None),
    ("shrinking", "4204510b05", "4205510b05", 0, [[2, 1], [4, 16777219], [8, 1], [16, 16777219]], None),
    ("nested", "1097160541000b41ff0171", "1097160541000b41fe0171", 0,
     [[0, 1057813, 0, 0], [3, 3], [8, 1058821, 8, 0], [13, 33556483], [17, 16777219]], None),
    ("over", "2007450d010b", "2007450d000b", 1,
     [[0, 1057813, 0, 0], [3, 1027], [8, 1058821, 8, 0], [12, 16778243], [19, 33556483]], None),
    ("early tail", "290300510d01", "290300520d01", 1, [[0, 1040], [1, 2], [3, 3], [8, 2049], [26, 33556483]], None),
    ("padded", "42808020834200520d00", "42808020834200510d00", 0, [[0, 16], [1, 4096], [3, 3], [8, 1], [23, 16777219]], "TailWalk.unused"),
    ("coded prefix", "109216450d00", "109216450d01", 1, [[0, 1040], [1, 5122], [3, 3], [8, 1058821, 8, 0], [20, 33556483]], None),
    ("holder", "4200510d010b", "4201510d010b", 0, [[0, 1056789, 0, 0], [3, 3], [8, 1], [13, 16777219]], None),
    ("wide prefix", "0b410041ff01712108", "0b410141ff01712108", 1,
     [[0, 1040], [3, 3], [4, 5123], [8, 2049], [22, 33556483]], None),
    # Ask the elements, and then the struct, about links into a pool too.
    ("elements", "290300410110911605", "290300410010911605", 1, [[0, 1057797, 0, 0], [8, 528], [10, 1027], [15, 33555459]], None),
    ("bounded", "20014101109116", "20014100109116", 1, [[0, 1040], [3, 3], [9, 1057285, 9, 0], [14, 33554947]], None),
    # Stores the wrong memo code and still returns the right answer.
    ("holder", "0d0041022104", "0d0041012104", 1, [[0, 1057813, 0, 0], [3, 3], [8, 1058821, 8, 0], [13, 16779267]], "TailStore.execute"),
]


def items(nodes, first):
    return list(capture.chain(capture.ReadTable(nodes), first))


def selections(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    functions = body.evidence["functions"]
    entry = functions[0]
    plan = entry["tail_query"]
    assert entry["function"] == NAME and entry["walk"] == [0, 4] and entry["revision"] == plan["keys"] == 5
    assert not entry.keys() & {"fold", "descent", "descent_query"}
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)

    def block(n, arm="right"):
        return items(nodes, nodes[n[arm]]["first"])

    _, lookup, hit, _, row, branch, store, answer = block(nodes[root])
    probe = nodes[lookup["right"]]
    key = items(nodes, probe["first"])[1]
    tail, owns, inner, search = block(branch)
    _, first, loop, last = block(search)
    call, stop = nodes[plan["target"]], nodes[plan["stop"]]
    assert loop["id"] == plan["loop"] and nodes[inner["right"]]["right"] == call["id"]
    field, _, advance = block(loop)
    changes = [
        (items(nodes, probe["first"])[2], "integer", 26),
        (nodes[nodes[hit["left"]]["right"]], "integer", 1),
        (items(nodes, store["first"])[2], "integer", 26),
        (nodes[answer["first"]], "symbol", lookup["symbol"]),
        # The descent has to ask for the tail, and only once a level.
        (items(nodes, call["first"])[1], "symbol", key["symbol"]),
        (items(nodes, call["first"])[0], "symbol", key["symbol"]),
        (call, "symbol", probe["symbol"]),
        (inner, "right", owns["right"]),
        (nodes[inner["right"]], "integer", 33),
        # Leave the field search in another way, or at another field.
        (stop, "symbol", root),
        (stop, "kind", 35),
        (loop, "left", nodes[loop["left"]]["left"]),
        (loop, "captures", root),
        (field, "next", advance["id"]),
        (advance, "next", stop["id"]),
        (first, "right", tail["right"]),
        (last, "third", loop["right"]),
        (branch, "third", search["right"]),
        (row, "type_id", 5),
    ]
    book = (folder / "Proof.bendtt").read_text()
    tree = (folder / "Capture.bend").read_text()
    kernel.audit_tree(book, tree, functions)
    refused = 0
    for node, field_name, wrong in changes:
        prior = node[field_name]
        assert prior != wrong, (node["id"], field_name)
        node[field_name] = wrong
        what = f"{node['id']}.{field_name}"
        try:
            variant = capture.capture_root(ir, root)
        except ValueError:
            refused += 1
        else:
            # The change still projects, so it must fit neither the source
            # text nor the tree that the proof is about.
            other = variant.modules()["Capture.bend"]
            assert other != tree, what
            for audit, *args in ((syntax.check_syntax, variant.evidence, variant.checked_rows, sources),
                                 (kernel.audit_tree, book, other, functions)):
                try:
                    audit(*args)
                except ValueError:
                    continue
                raise AssertionError(f"accepted {what} in {audit.__name__}")
        node[field_name] = prior
    print("Rejected", len(changes), "changes to checked IR,", refused, "without a projection")

    # Change the source under rows that stay as they were.
    module = entry["source"]
    text = sources[module]
    begin = text.index(b"fn cc_relative_tail_struct(")
    end = text.index(b"\n}", begin)
    edits = ((b"cc_memo_get2(p, id, 24)", b"cc_memo_get2(p, id, 26)"), (b"cached == 2", b"cached == 1"),
             (b"!root_struct_type", b" root_struct_type"), (b"cc_size_class(p, id) == 2", b"cc_size_class(p, id) == 1"),
             (b"array_kind == A_GROW ||", b"array_kind == A_GROW &&"), (b"!cc_self_run", b" cc_self_run"),
             (b"!tail_arr &&", b" tail_arr &&"), (b"cc_relative_tail_struct(p, tail_ty)", b"cc_relative_tail_struct(p, t.count)"),
             (b"tail_arr || tail_rec {", b"tail_arr && tail_rec {"), (b"field != t.tail", b"field == t.tail"),
             (b"!cc_fixed_storage", b" cc_fixed_storage"), (b"cc_region_width(p, n.type_id) != 0", b"cc_region_width(p, n.type_id) == 0"),
             (b"break;", b"continue;"), (b"field = n.next", b"field = n.first"),
             (b"element, true)", b"element, false)"), (b"cc_relative_fields(p, id, true)", b"cc_relative_fields(p, id, false)"),
             (b"24, res)", b"24, true)"))
    for before, after in edits:
        inside = text[begin:end]
        assert inside.count(before) == 1, before
        changed = text[:begin] + inside.replace(before, after) + text[end:]
        try:
            syntax.check_syntax(body.evidence, body.checked_rows, {**sources, module: changed})
        except ValueError:
            continue
        raise AssertionError(f"accepted source {after}")
    print("Rejected", len(edits), "changes to the tail source")
    return book


def bindings(record, source, code, book):
    target = record["wasm"]
    layout.audit_layout(code, target, source["functions"])
    kernel.audit_inputs(book, record["signature"], source, NAME, target)
    kernel.audit_encoding(book, code, target)
    kernel.audit_links(book, code, target)
    root = target["function_index"]
    assert target["recursive"] and target["calls"].count([root, 2]) == 1
    # The queries in linking order, with the calls that each makes to itself.
    names = {c["function_index"]: c["name"] for c in target["callees"]}
    assert [(names[i], n) for i, n in zip(target["nested"], target["layered"])] == QUERIES
    # Every link has its own theorem. None may be dropped.
    links = [("recursion", "back-reference"), ("direct", "non-loop"), ("cursor_loop", "")]
    for i in target["nested"]:
        links += [(f"field_loop{i}", ""), (f"return{i}", "")]
    for label, why in links:
        name = "Target_3a_" + label.replace("_", "__")
        assert f"\n{name} :" in book, label
        reject(why, kernel.audit_links, book.replace(f"\n{name} :", "\nother :"), code, target)
    for changed in (target["layered"][1:], [0, *target["layered"][1:]], [4, *target["layered"][1:]]):
        reject("", kernel.audit_links, book, code, {**target, "layered": changed})
    # The source fixes how often each query calls itself.
    for changed in (target["layered"][::-1], [2, *target["layered"][1:]]):
        assert changed != target["layered"]
        reject("", kernel.audit_inputs, book, record["signature"], source, NAME, {**target, "layered": changed})
    for key in ("layered", "nested"):
        reject("", kernel.audit_links, book, code, {k: v for k, v in target.items() if k != key})
    print("Rejected", len(links) + 7, "changes to the linked queries")


def conditions(folder, source, book):
    rules = json.loads((folder / "contracts.json").read_bytes())

    def audit(changed):
        contracts.parse_contracts(json.dumps(changed).encode(), source).audit(
            book, kernel.contract_nat, kernel.constructor)

    audit(rules)
    count = 0
    # A changed rule has to fail either when it is read or against the proof.
    for at, value in (((1, 2), "nodes"), ((3,), "p"), ((4, 2), 9), ((4, 4), "element"), ((5, 1), "next"), ((5, 2), "first"),
                      ((6, 2), 18), ((7, 1), 6), ((7, 3), 5), ((7, 4), 5), ((7, 5), "element"), ((7, 6), "count"),
                      ((8, 1), 12), ((8, 2), "element"), ((9, 1), 5), ((10, 3), 21), ((10, 4), "cc_memo_id"),
                      ((11, 1), "element"), ((11, 2), 5), ((11, 3), 5), ((11, 2), 4), ((11, 0), "tuple")):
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
        raise AssertionError(f"accepted changed tail condition at {at}")
    # A callee whose own calls were not checked must say so, and only a
    # callee without a return summary may.
    for name, checked in (("cc_fixed_storage", None), ("cc_region_width", None), ("cc_relative_fields", None),
                          ("cc_size_class", "entry"), (NAME, "entry"), ("cc_fixed_storage", "calls")):
        changed = copy.deepcopy(rules)
        rule, = (r for r in changed if r["function"] == name)
        if checked is None:
            del rule["checked"]
        else:
            assert "checked" not in rule or rule["checked"] != checked
            rule["checked"] = checked
        reject("", audit, changed)
        count += 1
    print("Rejected", count, "changed tail conditions")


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
    subprocess.run(["node", HERE / "relative_tail_struct.mjs", folder / "Module.wasm"], input=json.dumps(data),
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
