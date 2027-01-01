"""Rejection controls and runtime cases for a cc_frame_size receipt.

Run python3 tests/frame_size.py PATH with a proof folder, a receipt or
the module.json of a full -O2 batch.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import callee_prefix, checked_rows, reject_wasm, share_callees
from recursive_wasm import reject
from trusted import capture, contracts, kernel, layout, syntax

HERE = Path(__file__).resolve().parent
NAME, HELPER = "cc_frame_size", "cc_root_component_size"

QUERIES = [("cc_size_class", 1), ("cc_image_fields", 2), ("cc_relative_tail_struct", 1), ("cc_fixed_storage", 2),
           ("cc_region_width", 3), ("cc_relative_fields", 2)]

# Same-length edits with the answer and memo writes that each one gives. No
# list means the writes of the original body. Where a lemma is named, the
# kernel must also refuse it for the new code.
EDITS = [
    ("negative", "0d0042002102", "0d0042012102", 1, None, None),
    ("text", "4218", "4219", 25, [[7, 2097160, 7, None, 25]], None),
    ("run", "004220", "004221", 33,
     [[0, 1, 0], [7, 2, 7], [34, 1, 34], [35, 34, 35], [36, 2097156, 36, None, 33]], None),
    ("empty owner", "0b4200", "0b4201", 1, [[23, 2097157, 23, None, 1]], None),
    ("owner", "0051", "0052", 24,
     [[0, 17, 0], [1, 2, 1], [3, 18874375, 3, None, 24], [8, 1, 8], [12, 2, 12], [19, 3, 19],
      [22, 2097159, 22, None, 24]], None),
    # Subtract each component from the root.
    ("owner", "81167c21", "81167d21", -52,
     [[0, 19932181, 0, 0, 8], [1, 2, 1], [3, 18874375, 3, None, 24], [8, 1058821, 8, 0],
      [12, 18874374, 12, None, 2], [19, 35653639, 19, None, 32], [22, 2097159, 22, None, -52]], "FrameLinked.opened"),
    # The length word before a relative tail has 8 bytes.
    ("tail", "00420820", "00420920", 33,
     [[0, 1057813, 0, 0], [3, 18874375, 3, None, 24], [8, 1058821, 8, 0],
      [19, 35653639, 19, None, 33]], "FrameLinked.opened"),
    ("nested tail", "1080167c21030c", "1080167d21030c", 24,
     [[0, 1057813, 0, 0], [2, 1057797, 2, 0], [3, 18874375, 3, None, 24], [8, 1058821, 8, 0],
      [19, 35653639, 19, None, -16], [20, 35653639, 20, None, 24]], None),
    # Add a field's checked size to its frame again.
    ("holder", "7d7c", "7d7d", 36,
     [[0, 18874389, 0, None, 8], [3, 18874375, 3, None, 24], [7, 2, 7], [15, 2097162, 15, None, 24],
      [16, 18874375, 16, None, 36]], "FrameLinked.opened"),
    ("padded", "00520d0020", "00521a0120", 80,
     [[0, 17, 0], [3, 18874375, 3, None, 24], [7, 2, 7], [15, 2097162, 15, None, 24], [17, 18874375, 17, None, 80]], None),
    ("pair", "420d", "420c", 24, [[26, 18874372, 26, None, 24]], None),
    ("pair", "0751", "0752", 16, [[26, 18874372, 26, None, 16]], None),
    ("mixed", "0351", "0352", 88,
     [[0, 17, 0], [1, 18874372, 1, None, 0], [3, 18874372, 3, None, 24], [5, 18874372, 5, None, 32], [7, 2, 7],
      [15, 2097162, 15, None, 24], [27, 18874372, 27, None, 88]], None),
    ("mixed", "005205", "005105", 88,
     [[0, 17, 0], [1, 18874372, 1, None, 0], [3, 18874372, 3, None, 24], [5, 18874372, 5, None, 32], [7, 2, 7],
      [15, 2097162, 15, None, 24], [27, 18874372, 27, None, 88]], None),
    ("mixed", "0d00200342087c21030c", "0d00200342097c21030c", 98,
     [[0, 17, 0], [3, 18874372, 3, None, 24], [5, 18874372, 5, None, 32], [7, 2, 7], [15, 2097162, 15, None, 24],
      [27, 18874372, 27, None, 98]], None),
    ("small", "09520d0020", "09520d0120", 1,
     [[0, 19922948, 0, 0, 0], [2, 19922948, 2, 0, 0], [29, 19922949, 29, 0, 1]], None),
    ("small", "08520d0020", "08521a0120", 16,
     [[0, 18874372, 0, None, 8], [2, 18874372, 2, None, 1], [29, 18874373, 29, None, 16]], None),
    ("large", "04570d0020", "04571a0120", 24,
     [[0, 19922965, 0, 0, 8], [2, 19922949, 2, 0, 1], [3, 19922951, 3, 1, 24], [7, 2, 7],
      [14, 19922949, 14, 0, 16], [15, 3145738, 15, 1, 24], [16, 19922951, 16, 2, 60], [18, 19922951, 18, 2, 76], [30, 19922949, 30, 2, 24]], None),
    ("small", "0057", "0053", 17, [[0, 19922948, 0, 0, 8], [2, 19922948, 2, 0, 1], [29, 19922949, 29, 0, 17]], None),
    ("regions", "0d00200342087c21030b", "0d00200342097c21030b", 41,
     [[0, 19922964, 0, 0, 8], [3, 19922948, 3, 1, 24], [31, 19922949, 31, 1, 41]], None),
    # Stores the size without its flag and still returns the right answer.
    ("int", "72", "71", 8, [[0, 0, 0, None, 8]], "FramePublish.flagged"),
]


def items(nodes, first):
    return list(capture.chain(capture.ReadTable(nodes), first))


def selections(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    functions = body.evidence["functions"]
    entry = functions[0]
    plan = entry["frame"]
    assert entry["function"] == NAME and entry["walk"] == [0, 4] and entry["revision"] == plan["keys"] == 5
    assert functions[plan["helper"]]["function"] == HELPER and len(plan["loops"]) == 4 and len(plan["targets"]) == 5
    assert not entry.keys() & {"fold", "descent", "descent_query", "tail_query"}
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)

    def block(n, arm="right"):
        return items(nodes, nodes[n[arm]]["first"])

    _, hit, start, image, _, store, mark, answer = block(nodes[root])
    run = nodes[image["third"]]
    _, owner = block(run, "third")
    tail = nodes[owner["third"]]
    record = nodes[tail["third"]]
    pair = nodes[record["third"]]
    choice = nodes[pair["third"]]
    loops = [nodes[i] for i in plan["loops"]]
    assert [loops[0], loops[1], loops[2], loops[3]] == [block(owner)[1], block(record)[2], block(pair)[1], block(choice)[2]]
    # In the order of capture: the helper's call and those of the tail, the
    # records, the tuples and the enums.
    back, last, field, item, payload = [nodes[i] for i in plan["targets"]]
    component = nodes[block(block(loops[0])[0])[0]["right"]]
    sized, seeded = block(record)[0], block(choice)[3]
    size, grown = nodes[block(image)[0]["right"]], nodes[block(tail)[0]["right"]]
    changes = [
        (nodes[start["right"]], "integer", 1),
        (size, "integer", 32),
        (nodes[block(run)[0]["right"]], "integer", 24),
        (nodes[store["right"]], "symbol", nodes[answer["first"]]["symbol"] - 1),
        (nodes[answer["first"]], "symbol", nodes[items(nodes, last["first"])[0]["id"]]["symbol"]),
        (nodes[mark["left"]], "symbol", nodes[store["left"]]["symbol"]),
        (nodes[nodes[block(hit)[0]["first"]]["left"]], "right", image["left"]),
        # Skip a kind of type, or ask about it in another way.
        (image, "third", owner["id"]),
        (owner, "third", record["id"]),
        (tail, "third", pair["id"]),
        (record, "third", choice["id"]),
        (nodes[tail["left"]], "symbol", nodes[image["left"]]["symbol"]),
        # Another function for a nested frame.
        (component, "symbol", root),
        (component, "symbol", field["symbol"]),
        (field, "symbol", component["symbol"]),
        (back, "symbol", component["symbol"]),
        (last, "symbol", nodes[image["left"]]["symbol"]),
        # Another sum.
        (grown, "integer", 22),
        (nodes[grown["left"]], "integer", 9),
        (nodes[block(nodes[block(loops[1])[1]["id"]])[0]["right"]], "integer", 21),
        (sized, "right", start["right"]),
        (nodes[seeded["right"]], "integer", 22),
        (nodes[block(block(loops[2])[1])[0]["right"]], "integer", 24),
        (nodes[block(loops[2])[1]["left"]], "integer", 52),
        # Leave a loop in another way, or at another field.
        *((loop, "left", nodes[loop["left"]]["left"]) for loop in loops),
        *((loop, "captures", root) for loop in loops),
        (block(loops[3])[1], "left", loops[3]["left"]),
        (block(loops[0])[0], "next", -1),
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
    begin = text.index(b"fn cc_frame_size(")
    end = text.index(b"\n}", text.index(b"fn cc_root_component_size("))
    edits = ((b"(1 << 21)) != 0", b"(1 << 20)) != 0"), (b"cc_memo_id == (type_id as i32)", b"cc_memo_id != (type_id as i32)"),
             (b"size = 24", b"size = 32"), (b"size = 32", b"size = 24"), (b"if root_struct_type", b"if cc_image_type  "),
             (b"cc_root_component_size(p, p.nodes[field].type_id)", b"cc_frame_size(p, p.nodes[field].type_id)         "),
             (b"size = 8 + cc_frame", b"size = 8 - cc_frame"), (b"p.nodes[t.tail]", b"p.nodes[t.size]"),
             (b"size = t.size; var", b"size = 0     ; var"), (b" - p.types[n.type_id].size", b" + p.types[n.type_id].size"),
             (b"storage != 0 { size += 8; }", b"storage != 0 { size += 9; }"), (b"kind == TY_REF ||", b"kind == TY_REF &&"),
             (b"vsize > payload", b"vsize < payload"), (b"t.length_storage + payload", b"t.length_storage - payload"),
             (b"cc_region_width(p, type_id) > 0", b"cc_region_width(p, type_id) < 0"), (b"cc_frame_size_cache = size", b"cc_frame_size_cache = 0   "),
             (b"|= (1 << 21)", b"|= (1 << 20)"), (b"storage == 1", b"storage == 2"), (b"return 10;", b"return 11;"),
             (b"    return cc_frame_size(p, type_id);", b"    return cc_frame_size(p, 0      );"))
    for before, after in edits:
        inside = text[begin:end]
        assert inside.count(before) == 1, before
        changed = text[:begin] + inside.replace(before, after) + text[end:]
        try:
            syntax.check_syntax(body.evidence, body.checked_rows, {**sources, module: changed})
        except ValueError:
            continue
        raise AssertionError(f"accepted source {after}")
    print("Rejected", len(edits), "changes to the frame source")
    return book


def bindings(record, source, code, book):
    target = record["wasm"]
    layout.audit_layout(code, target, source["functions"])
    kernel.audit_inputs(book, record["signature"], source, NAME, target)
    kernel.audit_encoding(book, code, target)
    kernel.audit_links(book, code, target)
    root, helper = target["function_index"], target["helper"]
    assert target["recursive"] and target["calls"].count([root, 2]) == 5 and target["calls"].count([helper, 2]) == 1
    # The queries in linking order, with the calls that each makes to itself.
    names = {c["function_index"]: c["name"] for c in target["callees"]}
    assert names[helper] == HELPER
    assert [(names[i], n) for i, n in zip(target["nested"], target["layered"])] == QUERIES
    # Every link has its own theorem. None may be dropped.
    links = [("recursion", "back-reference"), ("direct", "non-loop"), ("cursor_loop", ""), ("helper", "helper index")]
    for i in target["nested"]:
        links += [(f"field_loop{i}", ""), (f"return{i}", "")]
    for label, why in links:
        name = "Target_3a_" + label.replace("_", "__")
        assert f"\n{name} :" in book, label
        reject(why, kernel.audit_links, book.replace(f"\n{name} :", "\nother :"), code, target)
    count = len(links)
    for changed in (target["layered"][1:], [0, *target["layered"][1:]], [4, *target["layered"][1:]]):
        reject("", kernel.audit_links, book, code, {**target, "layered": changed})
        count += 1
    # The source fixes how often each query calls itself.
    for changed in (target["layered"][::-1], [2, *target["layered"][1:]]):
        assert changed != target["layered"]
        reject("", kernel.audit_inputs, book, record["signature"], source, NAME, {**target, "layered": changed})
        count += 1
    # Only the function that calls back can stand between two frames.
    others = [root, target["nested"][0], next(i for i in names if i != helper and i not in target["nested"])]
    for changed in (*others, None, True, -1):
        reject("", kernel.audit_links, book, code, {**target, "helper": changed})
        count += 1
    reject("", kernel.audit_inputs, book, record["signature"], source, NAME, {**target, "helper": others[2]})
    for key in ("layered", "nested", "helper"):
        reject("", kernel.audit_links, book, code, {k: v for k, v in target.items() if k != key})
    reject("source traversal", kernel.audit_inputs, book, record["signature"], source, NAME,
           {k: v for k, v in target.items() if k != "helper"})
    # The checked source names the helper and its call back.
    for key, wrong in (("helper", 1), ("targets", source["functions"][0]["frame"]["targets"][1:]), ("links", 5)):
        changed = copy.deepcopy(source)
        changed["functions"][0]["frame"][key] = wrong
        reject("", kernel.audit_inputs, book, record["signature"], changed, NAME, target)
    print("Rejected", count + 8, "changes to the linked queries")


def statements(folder, record, source, book):
    """The certified statement has to name the pair query with the helper's own body."""
    target = record["wasm"]
    rules = kernel.read_contracts(folder / "contracts.json", source)
    bound = capture.walk_parameter(source["functions"][0])

    def audit(proof):
        return kernel.exact_checks(proof, record["signature"], target, rules, None, bound)

    checks = audit(book)
    assert "PROOF_3a_stale__frame : " in book
    body = f"Target_3a_callee{target['helper']} +Target_3a_queries"
    # Bind each of the warm and cold calls to the actual compiled pair.
    for law, calls in (("fresh__valid", 2), ("fresh__published", 3)):
        claim, = (line for line in book.splitlines() if line.startswith(f"BACKEND_3a_{law} : "))
        assert claim.count("Wasm_3a_pair__query Target_3a_code (Target_3a_inputs ") == calls, law
        assert claim.count(f"+Target_3a_recursion +Target_3a_helper {body} ") == calls, law
    other = f"Target_3a_callee{target['nested'][0]} +Target_3a_queries"
    edits = [("Wasm_3a_pair__query", "Wasm_3a_other__query"), ("+Target_3a_helper ", "+Target_3a_recursion "), (body, other),
             ("Target_3a_queries x1 ", "Target_3a_queries x0 ")]
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        for old, new in edits:
            assert checks[name].count(old) == 1, (name, old)
            before = f"{label} : {checks[name]} ="
            assert book.count(before) == 1, name
            reject(f"unexpected {label} statement", audit, book.replace(before, before.replace(old, new)))
    print("Rejected", 3 * len(edits), "changed statements about the pair of functions")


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
                      ((11, 1), "element"), ((11, 2), 5), ((11, 3), 5), ((11, 2), 4), ((11, 0), "tuple"), ((12, 1), "count"),
                      ((12, 2), "size"), ((12, 3), "size"), ((12, 4), 20), ((12, 5), 24), ((12, 6), "mode"), ((12, 7), 4),
                      ((12, 8, 2), 42), ((12, 0), "tail")):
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
        raise AssertionError(f"accepted changed frame condition at {at}")
    # A callee whose own calls were not checked must say so, and only a
    # callee without a return summary may.
    for name, checked in (("cc_fixed_storage", None), ("cc_region_width", None), ("cc_relative_fields", None),
                          ("cc_size_class", "entry"), (NAME, "entry"), ("cc_fixed_storage", "calls"), ("cc_relative_tail_struct", None)):
        changed = copy.deepcopy(rules)
        rule, = (r for r in changed if r["function"] == name)
        if checked is None:
            del rule["checked"]
        else:
            assert "checked" not in rule or rule["checked"] != checked
            rule["checked"] = checked
        reject("", audit, changed)
        count += 1
    print("Rejected", count, "changed frame conditions")


def quote_controls(folder):
    """Share only a byte-identical callee list, including its encoding proofs."""
    source = (folder / "Target.bend").read_text().partition("law linkage:")[0]
    prefix = callee_prefix(source)
    assert prefix and "def queries(" in prefix
    with tempfile.TemporaryDirectory() as tmp:
        case = Path(tmp)
        changed = source.replace("def queries(", "def other_queries(", 1)
        for group in ([source, changed], ["def code()", "def code()"]):
            assert share_callees(case, group) == group
            assert not (case / "SharedQuote.bend").exists()
        first, second = share_callees(case, [source, source])
        # Only imports that no declaration uses may be missing.
        lines = prefix.splitlines()
        kept = (case / "SharedQuote.bend").read_text().splitlines()
        assert [x for x in kept if not x.startswith("import ")] == [x for x in lines if not x.startswith("import ")]
        dropped = [x for x in lines if x.startswith("import ") and x not in kept]
        assert set(kept) <= set(lines)
        for line in dropped:
            alias = line.rpartition(" as ")[2]
            assert alias != line and not any(f"{alias}." in x for x in kept if not x.startswith("import ")), line
        assert first == second and "SharedQuote.callee" in first
        # One body is shared alike, for later requests of the same function.
        assert share_callees(case, [source]) == [first]
        assert "def code" in first and "def encoding" in first


def runtime(folder, record, book):
    quote_controls(folder)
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
    data = dict(index=target["function_index"], helper=target["helper"], digest=kernel.digest(raw), edits=edits)
    subprocess.run(["node", HERE / "frame_size.mjs", folder / "Module.wasm"], input=json.dumps(data),
                   text=True, timeout=120, check=True)
    for goal, variants in lemmas.items():
        if goal is not None:
            reject_wasm(folder, record, variants, goal=goal)


def member(path, name):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_bytes())["functions"]
        root, = (f["root"] for f in members if f["function"] == name)
        folder /= f"function-{root}"
    return folder


def check(path):
    folder = member(path, NAME)
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == NAME and record["verdict"] == kernel.VERDICT
    assert record["wasm"]["optimization"] == 2
    source = json.loads((folder / "capture.json").read_bytes())
    capture.replay_rows(folder)
    book = selections(folder)
    assert {"retry", "cold_start", "preserves", "fresh_published", "valid_update",
            "valid_exact", "fresh_valid", "cold_array", "fresh_array"} <= record["claims"].keys()
    bindings(record, source, (folder / "Module.wasm").read_bytes(), book)
    statements(folder, record, source, book)
    conditions(folder, source, book)
    runtime(folder, record, book)


if __name__ == "__main__":
    check(sys.argv[1])
