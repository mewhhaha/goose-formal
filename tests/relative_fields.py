"""Check the source search, links, conditions, runtime and execution of cc_relative_fields.

Run python3 tests/relative_fields.py PATH with a member receipt or proof
directory from a full -O2 proof.
"""
import copy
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
from recursive_wasm import reject
from tools import extractor
from trusted import capture, contracts, kernel, layout, syntax

NAME = "cc_relative_fields"
INT, BOOL, REF, ARRAY, STRUCT, ENUM, TUPLE = 3, 2, 7, 5, 8, 9, 13
FIXED, VAR, LIMITED, GROW = 0, 1, 2, 3
PAD = 1 << 19
KEEP = 0xa0000000


def tables():
    types, nodes, name = [], [], {}

    def add(label, kind, children=(), **extra):
        first = -1
        for child in reversed(children):
            padded = isinstance(child, tuple)
            nodes.append(dict(flags=PAD if padded else 0, first=-1, next=first,
                              type=name[child[0] if padded else child]))
            first = len(nodes) - 1
        row = dict(kind=kind, element=-1, count=0, declaration=-1, first=-1, mode=0, width=-1, pool=-1)
        if kind in (STRUCT, ENUM):
            row["declaration"] = len(nodes)
            # The kind of a type selects this column, so its own is a decoy.
            row["first"] = name["pooled"] if "pooled" in name else -1
            nodes.append(dict(flags=0, first=first, next=-1, type=-1))
        elif kind == TUPLE:
            row["first"] = first
        name[label] = len(types)
        types.append({**row, **extra})

    # Rows 0 and 1 also give each link list more than one cold sibling.
    add("int", INT)
    add("bool", BOOL)
    add("plain", REF)
    add("relative", REF, width=4)
    add("narrow", REF, width=0)
    add("pooled", REF, width=4, pool=0)
    for label in ("relative", "pooled", "plain"):
        element = name[label]
        add("fixed " + label, ARRAY, element=element, mode=FIXED, count=2)
        add("limited " + label, ARRAY, element=element, mode=LIMITED, count=0)
        add("open " + label, ARRAY, element=element, mode=LIMITED, count=-1)
        add("grow " + label, ARRAY, element=element, mode=GROW)
        add("variable " + label, ARRAY, element=element, mode=VAR)
    for label, kind in (("struct", STRUCT), ("enum", ENUM), ("tuple", TUPLE)):
        add(label, kind, ["int", "fixed relative", "bool"])
        add(label + " pooled", kind, ["int", "fixed pooled", "bool"])
        add(label + " padded", kind, [("fixed relative",), "bool"])
        add(label + " direct", kind, ["bool", "relative"])
        add(label + " empty", kind)
        add(label + " nested", kind, ["fixed plain", "tuple" if label == "tuple" else label, "int"])
    add("undeclared", STRUCT, declaration=-1)
    add("no variant", ENUM, declaration=-1)
    add("mixed", STRUCT, ["enum pooled", "relative"])
    add("deep", ARRAY, element=name["struct nested"], mode=FIXED, count=1)
    return types, nodes, name


def cases():
    """Follow the source on plain tables and trace its memo writes."""
    types, nodes, name = tables()
    result = {}

    def kind(i):
        return types[i]["kind"] if 0 <= i < len(types) else 0

    def query(memo, i, own):
        if not 0 <= i < len(types):
            return False
        shift = 10 if own else 8
        tag, flags = memo[i]
        if tag == i and flags >> shift & 3:
            return flags >> shift & 3 == 2
        t, answer = types[i], False
        if t["kind"] == REF:
            answer = t["width"] >= 0 and (not own or t["pool"] < 0)
        elif t["kind"] == ARRAY:
            if t["mode"] == FIXED or t["mode"] == LIMITED and t["count"] >= 0:
                answer = query(memo, t["element"], own)
        else:
            at = -1
            if t["kind"] in (STRUCT, ENUM) and t["declaration"] >= 0:
                at = nodes[t["declaration"]]["first"]
            elif t["kind"] == TUPLE:
                at = t["first"]
            while at >= 0:
                n = nodes[at]
                if (not n["flags"] & PAD and not (t["kind"] == TUPLE and kind(n["type"]) == REF)
                        and query(memo, n["type"], own)):
                    answer = True
                    break
                at = n["next"]
        tag, flags = memo[i]
        memo[i] = i, ((flags if tag == i else 0) & ~(3 << shift)) | (1 + answer) << shift
        return answer

    def case(label, steps, initial=None):
        memo = {i: (-1, 0xffffffff) for i in range(len(types))} | (initial or {})
        actions = []
        for key, own in steps:
            before = memo.copy()
            answer = query(memo, key, own)
            actions.append([str(key), int(own), int(answer), [[i, *memo[i]] for i in memo if memo[i] != before[i]]])
        assert label not in result
        result[label] = dict(initial=[[i, *v] for i, v in (initial or {}).items()], steps=actions)
        return [a[2] for a in actions]

    for label, i in name.items():
        for own in (False, True):
            # The second mode has its own bits. A repeated call reads them.
            case(f"{label} {'own' if own else 'any'}", [(i, own), (i, not own), (i, own)])
    size = len(types)
    # Row zero is an integer, so an early false would leave no memo.
    case("outside zero", [(0, False)])
    for own in (False, True):
        case(f"outside {own}", [(k, own) for k in (-1, -(1 << 63), size, 1 << 32, (1 << 63) - 1)])
    for i in (name["int"], name["relative"], name["struct"]):
        for code in (1, 2, 3):
            # A stored answer wins over the type in one mode only.
            case(f"any hit {i} {code}", [(i, False), (i, True)], {i: (i, KEEP | code << 8)})
            case(f"own hit {i} {code}", [(i, True), (i, False)], {i: (i, KEEP | code << 10)})
        case(f"other tag {i}", [(i, False), (i, True)], {i: (i + 1, KEEP | 0xf00)})
    child = name["fixed relative"]
    case("false child hit", [(name["struct"], False)], {child: (child, KEEP | 1 << 8)})
    case("true child hit", [(name["struct empty"], True), (name["struct"], True)], {child: (child, KEEP | 2 << 10)})

    both = lambda label: [s[2] for s in result[label + " any"]["steps"]][:2]
    assert both("struct") == [1, 1] and both("struct pooled") == [1, 0] and both("tuple direct") == [0, 0]
    assert both("struct direct") == [1, 1] and both("struct padded") == [0, 0] and both("open relative") == [0, 0]
    assert both("mixed") == [1, 1] and both("deep") == [1, 1] and both("narrow") == [1, 1]
    return dict(types=types, nodes=nodes, cases=result)


# Same-length edits with the case that each one changes.
EDITS = (
    ("own mode shares other memo bits", "410a21070b", "410c21070b", "int own"),
    ("pooled references are relative", "4200530b0541000b", "4200590b0541000b", "pooled own"),
    ("width read from the pool", "41d8006a", "41e8006a", "relative any"),
    ("another closed mode", "4202520d01", "4201520d01", "limited relative any"),
    ("open arrays forward", "4200530d010b", "4200590d010b", "open relative any"),
    ("count instead of element", "41086a410810fd17410810fd172903002006", "41106a410810fd17410810fd172903002006",
     "fixed relative any"),
    ("element asks the other question", "2903002006109116", "2903004100109116", "fixed pooled own"),
    ("field asks the other question", "ac2006109116", "ac4100109116", "struct pooled own"),
    ("structs use the enum tag", "4208520d00", "420c520d00", "struct any"),
    ("enums use another tag", "4209520d00", "420c520d00", "enum any"),
    ("tuples use another tag", "420d520d00", "420c520d00", "tuple any"),
    ("wrong padding flag", "4280802083420051", "4280801083420051", "struct padded any"),
    ("tuple references count", "200e420751", "200e420651", "tuple direct any"),
    ("a hit stores false", "410141ff01712108", "410041ff01712108", "struct any"),
    ("a true answer stores code 3", "410221050c01", "410321050c01", "relative any"),
    ("row zero lies outside", "2001420053047f", "2001420153047f", "outside zero"),
    ("the mode is the answer", "200821030c00", "200221030c00", "relative any"),
)


def runtime(folder, raw, target, book):
    kernel.audit_encoding(book, raw, target)
    kernel.audit_links(book, raw, target)
    start, end = target["instruction_offset"], target["end_offset"]
    body, edits = raw[start:end], []
    for label, old, new, case in EDITS:
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert body.count(before) == 1 and len(before) == len(after), (label, body.count(before))
        altered = raw[:start] + body.replace(before, after) + raw[end:]
        reject("Wasm instructions differ from the BendTT encoding theorem", kernel.audit_encoding, book, altered, target)
        edits.append([label, start + body.index(before), old, new, case])
    data = dict(index=target["function_index"], digest=kernel.digest(raw), edits=edits, **cases())
    subprocess.run(["node", HERE / "relative_fields.mjs", folder / "Module.wasm"], input=json.dumps(data),
                   text=True, timeout=90, check=True)


def links(record, source, raw, book, rules):
    """Bind the two recursive edges, the mode argument and both budgets."""
    target, signature = record["wasm"], record["signature"]
    root = target["function_index"]
    assert target["recursive"] and target["calls"].count([root, 3]) == 2 and not target.get("nested")
    layout.audit_layout(raw, target, source["functions"])
    kernel.audit_inputs(book, signature, source, NAME, target)
    for label, why in (("recursion", "back-reference"), ("backedge", "field-loop"), ("direct", "non-loop")):
        reject(why, kernel.audit_links, book.replace(f"Target_3a_{label} :", "other :"), raw, target)
    for j, call in enumerate(target["calls"]):
        if call[0] == root:
            changed = target["calls"].copy()
            changed[j] = [root, 2]
            reject("recursive function binding", kernel.audit_links, book, raw, {**target, "calls": changed})
    # Two i64 arguments are the profile of a nested search, whose edges have
    # another theorem.
    for kinds, why in ((["i64", "i64"], "missing direct field-loop self call"),
                       (["bool", "i64"], "recursive function binding"), (["i64"], "recursive function binding")):
        params = target["parameters"][:1] + kinds
        reject(why, kernel.audit_links, book, raw, {**target, "parameters": params})

    def audit(text):
        return kernel.exact_checks(text, signature, target, rules, None, capture.walk_parameter(source["functions"][0]))

    checked = audit(book)
    count = 0
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        expected = f"{label} : {checked[name]} ="
        for old, new in (("Wasm_3a_mode__query", "Wasm_3a_depth__query"), ("Semantics_3a_blank)) x0)", "Semantics_3a_blank)) x1)"),
                         ("Target_3a_recursion x1 ", "Target_3a_recursion x0 ")):
            assert expected.count(old) == 1, (label, old)
            reject(f"unexpected {label} statement", audit, book.replace(expected, expected.replace(old, new)))
            count += 1
    print("Rejected", count, "altered runners, budgets and receivers and eight altered links")


def conditions(folder, source):
    rules = json.loads((folder / "contracts.json").read_bytes(), object_pairs_hook=contracts.unique_keys)
    contracts.parse_contracts(json.dumps(rules).encode(), source)
    for j, value, why in ((8, ["tuple", 9, "first"], "separate kind tag"), (8, ["tuple", 5, "first"], "separate kind tag"),
                          (9, ["fixed", 1], "distinct fixed"), (9, ["fixed", 2], "distinct fixed"),
                          (3, "self_only", "signed i64 key parameter")):
        changed = copy.deepcopy(rules)
        entry, = (r["requires"] for r in changed if r["function"] == NAME)
        entry[j] = value
        reject(why, contracts.parse_contracts, json.dumps(changed).encode(), source)
    print("Rejected five inconsistent tuple, mode and key contracts")


def search(folder):
    """Change the recursive edges, the hit and the exit of the checked source."""
    capture.replay_rows(folder)
    ir, root, body = checked_rows(folder)
    nodes, entry = ir["nodes"], body.evidence["functions"][0]
    files = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, files)
    plan = entry["fold"]
    table = capture.ReadTable(nodes)

    def items(i):
        return list(capture.chain(table, nodes[i]["first"]))

    assert entry["function"] == NAME and entry["walk"] == [0, 4] and entry["revision"] == 5
    p, key, mode = items(root)[:3]
    loop, stop = nodes[plan["loop"]], nodes[plan["stop"]]
    decl, guard, advance = items(loop["right"])
    change, last = items(guard["right"])
    assert last is stop and stop["symbol"] == loop["id"]
    changes = [(change, "integer", 37), (stop, "symbol", root), (stop, "kind", 35), (stop, "next", advance["id"]),
               (guard, "next", -1), (advance, "integer", 37), (loop, "captures", root)]
    for name in ("direct", "target"):
        receiver, child, own = items(plan[name])
        changes += [(own, "symbol", p["symbol"]), (own, "kind", 15), (child, "left", own["id"]),
                    (receiver, "symbol", key["symbol"]), (nodes[plan[name]], "type_id", 5)]
    reject_ir(ir, root, changes)

    # The checked rows stay intact while the source tells another story.
    text = files[entry["source"]]
    begin = text.index(b"fn cc_relative_fields(")
    end = text.index(b"fn cc_fixed_storage(", begin)
    edits = ((b"res = true; break;", b"res = true;      "), (b"shift = 10", b"shift = 12"), (b"t.pool < 0", b"t.pool > 0"),
             (b"n.type_id, self_only", b"n.type_id, false    "), (b"t.element, self_only", b"t.element, false    "),
             (b"t.count >= 0", b"t.count <= 0"), (b"t.kind == TY_TUPLE && cc_kind", b"t.kind == TY_TUPLE || cc_kind"))
    for old, new in edits:
        inside = text[begin:end]
        assert inside.count(old) == 1, old
        altered = text[:begin] + inside.replace(old, new[:len(old)].ljust(len(old))) + text[end:]
        try:
            syntax.check_syntax(body.evidence, body.checked_rows, {**files, entry["source"]: altered})
        except ValueError:
            continue
        raise AssertionError(f"accepted changed source {new}")
    print("Rejected", len(edits), "edits that leave the checked rows behind")


def variants(record):
    """Compile valid programs that the search projection must refuse."""
    path = Path(record["module"])
    text = path.read_text()
    begin = text.index("recursive fn cc_relative_fields(")
    end = text.index("recursive fn cc_fixed_storage(", begin)
    head = text[text.index("        var field = -1;", begin):text.index("        while field >= 0", begin)]
    loop = text[text.index("        while field >= 0", begin):text.index("    cc_memo_set_bool(p, type_id, shift, res)", begin)]
    loop = loop[:loop.rindex("    }")]
    outer = ("    var res = false;\n", "    var res = false; var field = t.first;\n")
    late = ((head, "        let extra = 0;\n"), outer)
    tail = "    cc_memo_set_bool(p, type_id, shift, res);\n    return res;"
    cases = (
        ("cursor stored after the loop", (*late, (tail, tail.replace("res", "field == 1"))),
         "loop cursor outlives its loop", "loop cursor outlives its loop"),
        ("cursor saved after the loop", (*late, (tail, "    let at = field;\n" + tail.replace("res", "(at < 0)"))),
         "loop cursor outlives its loop", "loop cursor outlives its loop"),
        ("missing field loop", ((loop, "        res = field >= 0;\n"),),
         "expected a recursive field loop", "recursive call graph"),
    )
    compiler = os.environ.get("GOOSEW") or shutil.which("goosew")
    with tempfile.TemporaryDirectory() as work:
        (Path(work) / "native").symlink_to(path.parent.parent / "native")
        for j, (label, changes, trusted, model) in enumerate(cases):
            body = text[begin:end]
            for old, new in changes:
                assert body.count(old) == 1, (label, old)
                body = body.replace(old, new)
            folder = Path(work) / str(j)
            shutil.copytree(path.parent, folder)
            (folder / path.name).write_text(text[:begin] + body + text[end:])
            raw = subprocess.check_output([compiler, *record["flags"], folder / Path(record["source"]).name])
            ir = json.loads(raw)
            module, = (i for i, s in enumerate(ir["sources"]) if Path(s).name == path.name)
            chosen = capture.select(ir, NAME, None, module)["id"]
            reject(trusted, capture.capture_root, ir, chosen)
            result = subprocess.run([*extractor.command(len(raw)), NAME, str(chosen)], input=raw, capture_output=True)
            assert result.returncode and model in (result.stdout + result.stderr).decode(), (label, result)
    print("Rejected", len(cases), "compiled programs that keep the cursor or drop the loop")


def execution(folder, record):
    def pick(*labels):
        found = [(label, old, new) for label, old, new, _ in EDITS if label in labels]
        assert len(found) == len(labels)
        return found

    for goal, labels in (
        ("RelativeDispatch.evaluate", ("width read from the pool",)),
        ("RelativeArray.split", ("another closed mode",)),
        ("RelativeFields.evaluate", ("structs use the enum tag", "tuples use another tag")),
        ("RelativeArray.ask", ("element asks the other question",)),
    ):
        reject_wasm(folder, record, pick(*labels), goal=goal, isolated=True)


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    record = json.loads((folder / "receipt.json").read_bytes(), object_pairs_hook=contracts.unique_keys)
    assert record["function"] == NAME and record["verdict"] == kernel.VERDICT
    assert Path(record["module"]).name == "codegen_c_storage.goose" and record["wasm"]["optimization"] == 2

    def read(name):
        data = (folder / name).read_bytes()
        assert kernel.digest(data) == record["artifacts_sha256"][name], name
        return data

    source, raw, book = json.loads(read("capture.json")), read("Module.wasm"), read("Proof.bendtt").decode()
    assert {"total", "certified", "execution", "compiled"} <= record["checks"].keys()
    search(folder)
    variants(record)
    conditions(folder, source)
    links(record, source, raw, book, contracts.read_contracts(folder / "contracts.json", source))
    runtime(folder, raw, record["wasm"], book)
    execution(folder, record)


if __name__ == "__main__":
    check(sys.argv[1])
