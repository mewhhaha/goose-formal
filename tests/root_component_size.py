"""Rejection controls and runtime cases for a cc_root_component_size receipt.

Run python3 tests/root_component_size.py PATH with a proof folder, a receipt
or the module.json of a full -O2 batch. tests/frame_size.py covers the query
that both functions share.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_wasm
import frame_size
from frame_size import HELPER, NAME, QUERIES, items
from recursive_wasm import reject
from trusted import capture, contracts, kernel, layout, syntax

HERE = Path(__file__).resolve().parent

# Same-length edits of the checked function. Each one makes it return a
# number, or the frame of the named type.
EDITS = [
    ("coded", "2001420059", "2001420259", "coded", None),
    ("coded", "42035105", "42075105", "coded", None),
    ("coded", "41d0006a", "41c8006a", "coded", None),
    ("narrow", "42015105", "42025105", 10, None),
    ("coded", "420a2102", "420b2102", 11, "FrameLinked.helped"),
    ("grow", "2000200110801621", "2000200210801621", "int", "FrameLinked.helped"),
]


def selections(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    functions = body.evidence["functions"]
    entry = functions[0]
    pair, = (f for f in functions if "frame" in f)
    plan = pair["frame"]
    copy_ = functions[plan["helper"]]
    assert entry["function"] == HELPER and pair["function"] == NAME and "frame" not in entry
    # The function stands twice in the program, with slots of its own.
    assert copy_["root"] == entry["root"] and copy_["index"] != 0 and not set(copy_["slots"]) & set(entry["slots"])
    assert [f["index"] for f in functions if f["root"] == entry["root"]] == [0, copy_["index"]]
    assert copy_["index"] not in [f["index"] for f in capture.called_functions(functions)]
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)

    first, last = items(nodes, nodes[nodes[root]["right"]]["first"])
    ten = items(nodes, nodes[first["right"]]["first"])[0]
    both, stored = nodes[nodes[first["left"]]["left"]], nodes[nodes[first["left"]]["right"]]
    signed, kind = nodes[both["left"]], nodes[both["right"]]
    call = nodes[last["first"]]
    record, key = items(nodes, call["first"])
    changes = [
        (nodes[ten["first"]], "integer", 11),
        (nodes[signed["right"]], "integer", 1),
        (nodes[stored["right"]], "integer", 2),
        (first, "left", both["id"]),
        (first, "left", stored["id"]),
        (kind, "right", signed["right"]),
        (call, "symbol", nodes[root]["symbol"]),
        (key, "symbol", record["symbol"]),
        (first, "next", -1),
    ]
    book, tree = (folder / "Proof.bendtt").read_text(), (folder / "Capture.bend").read_text()
    kernel.audit_tree(book, tree, functions)
    refused = 0
    for node, field, wrong in changes:
        prior, what = node[field], f"{node['id']}.{field}"
        assert prior != wrong, what
        node[field] = wrong
        try:
            variant = capture.capture_root(ir, root)
        except ValueError:
            refused += 1
        else:
            other = variant.modules()["Capture.bend"]
            assert other != tree, what
            for audit, *args in ((syntax.check_syntax, variant.evidence, variant.checked_rows, sources),
                                 (kernel.audit_tree, book, other, functions)):
                try:
                    audit(*args)
                except ValueError:
                    continue
                raise AssertionError(f"accepted {what} in {audit.__name__}")
        node[field] = prior
    print("Rejected", len(changes), "changes to checked IR,", refused, "without a projection")
    return book


def bindings(record, source, code, book):
    target = record["wasm"]
    layout.audit_layout(code, target, source["functions"])
    kernel.audit_inputs(book, record["signature"], source, HELPER, target)
    kernel.audit_encoding(book, code, target)
    kernel.audit_links(book, code, target)
    main, query = target["function_index"], target["entered"]["index"]
    names = {c["function_index"]: c["name"] for c in target["callees"]}
    assert "recursive" not in target and target["helper"] == main and names[query] == NAME
    assert target["entered"]["calls"] == target["calls"].count([query, 2]) - 1 == 4
    assert [(names[i], n) for i, n in zip(target["nested"], target["layered"])] == QUERIES
    # Every link has its own definition or theorem. None may be dropped.
    links = ["helper", f"target{query}", f"return{query}", f"callee{main}", f"direct{query}", f"field_loop{query}"]
    for i in target["nested"]:
        links += [f"field_loop{i}", f"return{i}"]
    for label in links:
        name = "Target_3a_" + label.replace("_", "__")
        assert f"\n{name} :" in book, label
        reject("", kernel.audit_links, book.replace(f"\n{name} :", "\nother :"), code, target)
    others = [target["nested"][0], next(i for i in names if i != query and i not in target["nested"]), None, True, -1]
    wrong = [{"helper": i} for i in (query, *others)]
    wrong += [{"entered": {**target["entered"], "index": i}} for i in (main, *others)]
    wrong += [{"entered": {**target["entered"], "calls": n}} for n in (0, 3, 5, True)]
    wrong += [{"entered": {"index": query}}, {"entered": {**target["entered"], "depth": 1}}, {"recursive": True},
              {"layered": target["layered"][1:]}, {"layered": [0, *target["layered"][1:]]}]
    for changed in wrong:
        reject("", kernel.audit_links, book, code, {**target, **changed})
    dropped = [{k: v for k, v in target.items() if k != key} for key in ("layered", "nested", "helper", "entered")]
    for changed in dropped:
        reject("", kernel.audit_links, book, code, changed)
    # The checked source fixes the query, its helper and its own calls.
    # audit_links alone checks which entries the binding has.
    formed = [w for w in wrong[:-1] if w.get("entered", target["entered"]).keys() == target["entered"].keys()]
    for changed in (*dropped, *({**target, **w} for w in formed), {**target, "layered": target["layered"][::-1]}):
        reject("", kernel.audit_inputs, book, record["signature"], source, HELPER, changed)
    at = next(i for i, f in enumerate(source["functions"]) if "frame" in f)
    for key, value in (("helper", 1), ("targets", source["functions"][at]["frame"]["targets"][1:]), ("links", 5)):
        changed = copy.deepcopy(source)
        changed["functions"][at]["frame"][key] = value
        reject("", kernel.audit_inputs, book, record["signature"], changed, HELPER, target)
    print("Rejected", len(links) + len(wrong) + len(formed) + 2 * len(dropped) + 4, "changes to the linked queries")


def statements(folder, record, source, book):
    """The certified statement has to name the query and the function's own body."""
    target = record["wasm"]
    query, nested = target["entered"]["index"], target["nested"][0]
    rules = kernel.read_contracts(folder / "contracts.json", source)
    bound = capture.walk_parameter(source["functions"][0])

    def audit(proof):
        return kernel.exact_checks(proof, record["signature"], target, rules, None, bound)

    checks = audit(book)
    bodies = f"Target_3a_callee{query} Target_3a_code +Target_3a_queries"
    edits = [("Wasm_3a_enter__pair", "Wasm_3a_other__pair"), (f"+Target_3a_target{query} ", f"+Target_3a_target{nested} "),
             ("+Target_3a_helper ", f"+Target_3a_target{query} "), (bodies, bodies.replace(str(query), str(nested))),
             (bodies, bodies.replace("Target_3a_code", f"Target_3a_callee{target['function_index']}")),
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
    entry, query = ([i for i, r in enumerate(rules) if r["function"] == name][0] for name in (HELPER, NAME))
    frame = rules[query]["requires"]
    assert rules[query]["checked"] == "entry" and rules[entry]["requires"][2] == frame
    changes = [
        # The function reads the row of its type before the query tests it.
        (entry, "requires", frame), (entry, "requires", rules[entry]["requires"][1]),
        (entry, "requires", ["||", *rules[entry]["requires"][1:]]),
        (query, "requires", rules[entry]["requires"]), (query, "checked", "calls"), (query, "checked", None),
    ]
    for at, key, value in changes:
        changed = copy.deepcopy(rules)
        changed[at][key] = value
        if value is None:
            del changed[at][key]
        reject("", audit, changed)
    reject("", audit, rules[:query] + rules[query + 1:])
    print("Rejected", len(changes) + 1, "changed conditions")


def runtime(folder, record, book):
    raw, target = (folder / "Module.wasm").read_bytes(), record["wasm"]
    start, end = target["instruction_offset"], target["end_offset"]
    body, edits, lemmas = raw[start:end], [], {}
    for case, old, new, result, goal in EDITS:
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert body.count(before) == 1 and len(before) == len(after), (case, old)
        changed = raw[:start] + body.replace(before, after) + raw[end:]
        reject("Wasm instructions differ from the BendTT encoding theorem",
               kernel.audit_encoding, book, changed, target)
        edits.append([case, start + body.index(before), old, new, result])
        lemmas.setdefault(goal, []).append((f"{case} {old}", old, new))
    data = dict(index=target["entered"]["index"], helper=target["function_index"], digest=kernel.digest(raw), edits=[], parts=edits)
    subprocess.run(["node", HERE / "frame_size.mjs", folder / "Module.wasm"], input=json.dumps(data),
                   text=True, timeout=120, check=True)
    for goal, variants in lemmas.items():
        if goal is not None:
            reject_wasm(folder, record, variants, goal=goal, isolated=True)


def check(path):
    folder = frame_size.member(path, HELPER)
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == HELPER and record["verdict"] == kernel.VERDICT
    assert record["wasm"]["optimization"] == 2
    source = json.loads((folder / "capture.json").read_bytes())
    capture.replay_rows(folder)
    book = selections(folder)
    bindings(record, source, (folder / "Module.wasm").read_bytes(), book)
    statements(folder, record, source, book)
    conditions(folder, source, book)
    runtime(folder, record, book)


if __name__ == "__main__":
    check(sys.argv[1])
