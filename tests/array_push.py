"""Exercise functions that append to a growing array passed by reference."""
import copy
import json
from pathlib import Path
import re
import subprocess
import sys

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from root_append import interpret, reached, table, term, word
from trusted import capture, contracts, kernel, wasm
from trusted.layout import Reader


ROOT = Path(__file__).resolve().parents[1]
ONES = (1 << 64) - 1


def array(*xs):
    """One column of numbers."""
    return [[x] for x in xs]


def node(kind):
    return [[0, 0, kind]]


def result(rows):
    return rows if rows is None else f"S.Good{{S.Field{{0n, S.Table{{{term(rows)}}}, S.EmptyRecord{{}}}}}}"


def arguments(*args):
    flags = {True: "True{}", False: "False{}"}
    return ",".join(table(x) if isinstance(x, list) else flags[x] if isinstance(x, bool) else word(x) for x in args)


# Changes of the complete body, the arguments and the array that it leaves,
# or None if the interpreter must refuse it. A change that keeps to the
# rules has its own result.
OLD = [1, 2, 1, 0]
# The whole push of ws_push_unique_i32, from the address of the header to the
# store of the length, so that a body can push twice.
PUSH = (
    "2000411810fd17210220012103200228021445047f200228020405200241e90510ff17422088a70b41016a210442"
    "042108200228020822052802002206200528020849200620054b722008200520066bad5672044041e90510821800"
    "0b20062008a76a22073f004110744b04402007411076200741ffff037145456a3f006b4000417f46044041e90510"
    "8318000b0b2006410410fd1720033602002005200736020020022004360204"
)
CURSOR, LENGTH = "20052007360200", "20022004360204"
BODIES = {
    "expansion_hide": [
        ("no change", [], ([OLD], 7, True), [OLD, [7, ONES, 0, 1]]),
        ("the first row", [], ([], 7, False), [[7, ONES, 0, 0]]),
        ("another token", [("2001210a", "427f210a")], ([], 7, True), [[ONES, ONES, 0, 1]]),
        ("another flag", [("41002108", "41012108")], ([], 7, True), [[7, ONES, 1, 1]]),
        ("a shorter copy", [("fd174112fc0a0000", "fd174111fc0a0000")], ([OLD], 7, True), None),
        ("a longer copy", [("fd174112fc0a0000", "fd174113fc0a0000")], ([OLD], 7, True), None),
        ("no copy", [("2008411210fd172004411210fd174112fc0a0000", "")], ([OLD], 7, True), None),
        ("a copy from the next field", [("2004411210fd17", "200441086a411210fd17")], ([OLD], 7, True), None),
        ("a missing column", [("2007410110fd1720083a0000", "")], ([OLD], 7, True), None),
        ("a missing last column", [("2007410110fd1720043a0000", "")], ([OLD], 7, True), None),
        ("a column written twice", [("2007410110fd1720083a0000", "2007410110fd1720083a0000" * 2)], ([OLD], 7, True), None),
        ("a flag of four bytes", [("20083a0000", "2008360200")], ([OLD], 7, True), None),
        ("a frame that is too small for the row", [("41186a", "41106a")], ([OLD], 7, True), None),
        ("a column at the wrong place", [("200641106a", "200641116a")], ([OLD], 7, True), None),
        ("half of a number", [("200a370300200641086a", "200aa7360200200641086a")], ([OLD], 7, True), None),
        ("a column written after the copy", [("fc0a0000", "fc0a00002007410110fd1720083a0000")], ([OLD], 7, True), None),
        ("a frame that stays open", [("200324000b", "0b")], ([OLD], 7, True), None),
        ("no store of the cursor", [("20072009360200", "")], ([OLD], 7, True), None),
    ],
    "life_named_result_push": [
        ("no change", [], (node(18), array(5), 0), array(5, 0)),
        ("a name", [], (node(17), array(5), 0), array(5)),
        ("a kind after the names", [("4211570d01", "4212570d01")], (node(18), array(5), 0), array(5)),
        ("the kind as the element", [("2008370300", "2003ac370300")], (node(18), array(5), 0), None),
        ("half of the element", [("2008370300", "2008a7360200")], (node(18), array(5), 0), None),
        ("a push of a longer element", [("42082109", "42102109")], (node(18), array(5), 0), None),
        ("a store in the read-only record", [("2001411810fd172103", "200041003602002001411810fd172103")],
         (node(18), array(5), 0), None),
    ],
    "wchk_add_mdep": [
        ("empty", [], ([], 1, 2), [[1, 2]]),
        ("negative source", [], ([], (1 << 32) - 1, 2), []),
        ("negative module", [], ([[1, 2]], 1, 1 << 31), [[1, 2]]),
        ("two different rows", [], ([[1, 3], [3, 2]], 1, 2), [[1, 3], [3, 2], [1, 2]]),
        ("last row", [], ([[2, 1], [1, 2]], 1, 2), [[2, 1], [1, 2]]),
        ("first row", [], ([[1, 2], [2, 1]], 1, 2), [[1, 2], [2, 1]]),
        ("miss a duplicate", [("4200210b", "4201210b")], ([[1, 2]], 1, 2), [[1, 2], [1, 2]]),
        ("read the first field twice", [("1741046a410410", "1741006a410410")], ([[1, 2]], 1, 2), [[1, 2], [1, 2]]),
        ("bad row stride", [("a741086c6a", "a741046c6a")], ([[1, 2]], 1, 2), None),
        ("drop the row copy", [("2900003700000240", "2900001a1a0240")], ([[1, 2]], 1, 2), None),
        ("copy back into the array", [("21072006410810", "21072007410810")], ([[1, 2]], 1, 2), None),
        ("overlapping temporary rows", [("200341086a2205", "200341046a2205")], ([], 1, 2), None),
        ("second field offset", [("200541046a2106", "200541026a2106")], ([], 1, 2), None),
        ("publish the search copy", [("2005410810fd17290000", "2003410810fd17290000")], ([[1, 2]], 2, 1), None),
        ("write source twice", [("210620022107", "210620012107")], ([], 1, 2), [[1, 1]]),
    ],
    "ws_push_unique_i32": [
        ("a new value", [], (array(5, 6, 5), 9), array(5, 6, 5, 9)),
        ("a value of the array", [], (array(5, 6, 5), 6), array(5, 6, 5)),
        ("an empty array", [], ([], 9), array(9)),
        ("a search from the second element", [("42002109", "42012109")], (array(5, 6), 5), array(5, 6, 5)),
        ("a search of every other element", [("42017c2109", "42027c2109")], (array(5, 6), 6), array(5, 6, 6)),
        ("a stop at another value", [("20032001470d00", "20032001460d00")], (array(5, 5), 5), array(5, 5, 5)),
        ("a stop at another value, found", [("20032001470d00", "20032001460d00")], (array(5, 5), 6), array(5, 5)),
        ("a push after a match", [("0c040b0b", "0c030b0b")], (array(5), 5), array(5, 5)),
        ("a match that goes on", [("0c040b0b", "0c020b0b")], (array(5), 5), None),
        ("a cursor that never moves", [("42017c2109", "42007c2109")], (array(5), 9), None),
        ("a visit past the end", [("2009200a5a0d01", "2009200a560d01")], (array(5), 9), None),
        ("no test of the end", [("2009200a5a0d01", "")], (array(5), 9), None),
        ("a store during the search", [("28020021030240", "2802002103200041003602000240")], (array(5), 9), None),
        ("a store of the length during the search", [("28020021030240", "28020021032000200aa73602040240")],
         (array(5), 9), None),
        ("a store to an element during the search",
         [("28020021030240", "280200210320022009a741046c6a410410fd1720013602000240")], (array(5), 9), None),
        ("a load of one byte", [("280200210302", "2d0000210302")], (array(5), 9), None),
        ("the last element as the value", [("20012103", "")], (array(5), 9), None),
        ("the cursor as the value", [("20012103", "2009a72103")], (array(5), 9), None),
        ("a bound that changes", [("42017c2109", "42017c21094202210a")], (array(5), 9), None),
        ("a store of one byte", [("2003360200", "20033a0000")], (array(5), 9), None),
        ("a store of two bytes", [("2003360200", "20033b0100")], (array(5), 9), None),
        ("no store of the element", [("2006410410fd172003360200", "")], (array(5), 9), None),
        ("a push of a longer element", [("42042108", "42082108")], (array(5), 9), None),
        ("two pushes", [(PUSH, PUSH * 2)], (array(5), 9), array(5, 9, 9)),
        ("a second push at the old length", [(PUSH, PUSH.replace(LENGTH, "") + PUSH)], (array(5), 9), None),
        ("a second push at the old cursor", [(PUSH, PUSH.replace(CURSOR, "") + PUSH)], (array(5), 9), None),
        ("a second push that leaves the length", [(PUSH, PUSH + PUSH.replace(LENGTH, ""))], (array(5), 9), None),
    ],
    "cg_ws_push_unique_res": [
        ("a new value", [], (array(5, 6), 0, 9), array(5, 6, 9)),
        ("a value before the start", [], (array(5, 6), 1, 5), array(5, 6, 5)),
        ("a value after the start", [], (array(5, 6), 1, 6), array(5, 6)),
        ("a start past the end", [], (array(5, 6), 7, 6), array(5, 6, 6)),
        ("a negative start", [], (array(5, 6), -1, 5), None),
        ("no bounds check", [("200620055a044041abe700108418000b", "")], (array(5, 6), 1, 5), array(5, 6, 5)),
        ("no bounds check of a negative start", [("200620055a044041abe700108418000b", "")], (array(5, 6), -1, 5), None),
        ("an unsigned test", [("034020032004590d01", "0340200320045a0d01")], (array(5), -1, 9), array(5, 9)),
        ("a skipped search", [("024020032004590d00", "024020032004530d00")], (array(5), 0, 5), array(5, 5)),
        ("a store during the search", [("290300200251", "29030020004100360200200251")], (array(5), 0, 9), None),
        ("the length as the value", [("290300200251", "290300200451")], (array(1), 0, 9), array(1)),
        ("the first index as the value", [("2000411810fd172107200221032007", "2000411810fd17210720002007")], (array(5), 0, 9), None),
    ],
}


def check_bodies(folder, record, cases):
    """Interpret changed copies of the complete body on small inputs."""
    target = record["wasm"]
    body = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]
    arities = dict(target["calls"])
    place = record["signature"]["collected"]["parameter"]
    inputs, = re.findall(r"^def inputs\((.*)\) -> W.Locals:$", (folder / "Target.bend").read_text(), re.M)
    count = len(re.findall(r"\w+: ", inputs))
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S",
             "import ./Signed.bend as Z", "import ./Target.bend as Target"]
    for i, (label, edits, args, _) in enumerate(cases):
        code = body
        for old, new in edits:
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            assert code.count(old) == 1, (label, code.count(old))
            code = code.replace(old, new)
        images = wasm.Static(set(), set(), False, set(), None)
        quoted = wasm.Body.read(Reader(code), arities.get, [], images, False).declaration(None)
        quoted = quoted.split("law encoding")[0].replace("def code()", f"def code{i}()")
        terms += [quoted.replace(" callee", " Target.callee").replace("{callee", "{Target.callee"),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_collect(code{i}(),Target.inputs({arguments(*args)}{',0n' * (count - len(args))}),64n,{place}n,0n)\n"]
    interpret(folder, terms, [(label, result(rows)) for label, _, _, rows in cases])
    print("Interpreted", len(cases), "bodies that append to an array")


def refused(call, label):
    try:
        call()
    except ValueError:
        return
    raise AssertionError(f"accepted {label}")


def check_evidence(folder, record):
    """Refuse other claims about the array, its position and the search."""
    proof = (folder / "Proof.bendtt").read_text()
    data = json.loads((folder / "capture.json").read_bytes())
    signature = record["signature"]

    def audit(signature, data):
        kernel.audit_inputs(proof, signature, data, record["function"], record["wasm"])

    audit(signature, data)
    root = data["functions"][0]
    searches = "element_search" in root
    place = signature["collected"]["parameter"]
    edits = [
        ("another parameter", lambda s, f, d: s["collected"].update(parameter=place + 1)),
        ("a list that is not there", lambda s, f, d: s["collected"].update(list=[[0, 0]])),
        ("no pushes", lambda s, f, d: s.pop("collected")),
        ("no pushes in the evidence", lambda s, f, d: f.pop("collected")),
        ("a second array", lambda s, f, d: f["collected"].extend([[0, 0], [1, 0]])),
        ("a result", lambda s, f, d: f["results"].append(5)),
        ("a search that is not a flag", lambda s, f, d: f.update(element_search=1)),
        ("other stores", lambda s, f, d: f.update(stores=[0])),
        ("a helper that pushes", lambda s, f, d: d["functions"].append({**f, "index": 1})),
        ("a helper that searches", lambda s, f, d: d["functions"].append({**f, "index": 1, "collected": None})),
    ]
    if searches:
        edits.append(("a search without a push", lambda s, f, d: (s.pop("collected"), f.pop("collected"))))
    for label, edit in edits:
        other, changed = copy.deepcopy(data), copy.deepcopy(signature)
        edit(changed, other["functions"][0], other)
        refused(lambda: audit(changed, other), label)

    # The proof has to observe the array of this parameter, with no visits of a list.
    path = folder / "contracts.json"
    rules = contracts.read_contracts(path, data) if path.exists() else None

    def statements(signature):
        return kernel.exact_checks(proof, signature, record["wasm"], rules, None)

    checked = statements(signature)
    assert f"Target_3a_execution : {checked['execution']} =" in proof
    other = copy.deepcopy(signature)
    other["collected"]["parameter"] = place + 1
    refused(lambda: statements(other), "the result of another parameter")
    print("Rejected", len(edits) + 1, "changes to the evidence of a push")


def check_sources(folder):
    """Reject changed nodes of the push and of the search before it."""
    ir, root, _ = checked_rows(folder)
    nodes, types = ir["nodes"], ir["types"]
    inside = [nodes[i] for i in reached(nodes, nodes[root]["right"]) if i in nodes]
    push, = (n for n in inside if n["kind"] == 20 and ir["tokens"][n["token"]]["text"] == "push")
    array = nodes[push["first"]]
    item = nodes[array["next"]]
    ref = types[array["type_id"]]
    changes = [(push, "kind", 21), (push, "first", item["id"]), (push, "third", item["id"]), (push, "right", item["id"]),
               (array, "next", -1), (array, "type_id", ref["element"]), (item, "type_id", 1), (item, "next", array["id"]),
               (ref, "flags", 4), (ref, "size", 8), (types[ref["element"]], "kind", 6)]
    for loop in (n for n in inside if n["kind"] == 29):
        source, name, body = nodes[loop["left"]], nodes[loop["first"]], nodes[loop["right"]]
        found = nodes[body["first"]]
        end = nodes[nodes[found["right"]]["first"]]
        test = nodes[found["left"]]
        changes += [(loop, "kind", 28), (loop, "next", -1), (loop, "third", body["id"]), (loop, "left", test["id"]),
                    (loop, "right", found["id"]), (name, "type_id", 1), (name, "symbol", array["symbol"]),
                    (name, "next", name["id"]), (body, "first", end["id"]), (found, "kind", 28), (found, "left", source["id"]),
                    (found, "third", found["right"]), (found, "next", found["id"]), (end, "kind", 36),
                    (end, "first", item["id"]), (end, "symbol", push["symbol"]), (test, "integer", 21), (test, "left", source["id"])]
        if source["kind"] == 46:
            changes += [(source, "integer", 18), (source, "flags", source["flags"] | 1024), (source, "right", source["left"]),
                        (source, "left", source["right"]), (nodes[source["left"]], "type_id", 4)]
        else:
            changes += [(source, "symbol", item["symbol"]), (source, "type_id", ref["element"])]
    reject_ir(ir, root, changes)


def fixture(goosew):
    """Compare capture and model on small functions, and refuse the shapes around them."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    source = Path(__file__).with_suffix(".goose")
    pairs, low = [[4, 5, 1], [4, 6, 0]], (1 << 32) - 1
    cases = {
        "hide": [((pairs, 3), [*pairs, [3, low, 0]]), (([], -2), [[low - 1, low, 0]])],
        "unique": [((pairs, 4, 6), pairs), ((pairs, 5, 6), [*pairs, [5, 6, 0]]), ((pairs, low, 6), pairs), (([], 0, 0), [[0, 0, 0]])],
        "from_start": [((array(9, 1), 1, 3), array(9, 1, 3)), ((array(9, 1), 0, 3), array(9, 1)),
                       ((array(9), 5, 3), array(9, 3)), ((array(9), -1, 3), None)],
        "beside": [(([[7, 1], [8, low]], array(7), 0), array(7)), (([[7, 1], [8, low]], array(8), 0), array(8, 7)),
                   (([[7, 1], [8, low]], array(7), 1), array(7)), (([], array(7), 0), None)],
        # The search sees the element that was just added.
        "after_push": [((array(3), 5), array(3, 5)), (([], 5), array(5))],
    }
    for name, examples in cases.items():
        out = subprocess.check_output([ROOT / "gooxedo", "goals", "--library", source, name],
                                      text=True, stderr=subprocess.DEVNULL)
        check_examples(Path(out.splitlines()[-1]), [(arguments(*args), True, result(rows) or "S.Fault{}") for args, rows in examples],
                       model=True)
    ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    names = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {names[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name in ("twice", "short_range", "pushed_first", "stops", "both", "stored", "popped", "counted", "text", "nested"):
        try:
            capture.capture_root(ir, roots[name])
        except ValueError as exc:
            print("Refused", name, "with", exc)
        else:
            raise AssertionError(f"captured {name}")


# Arguments, whether the conditions hold, and the array after the call.
EXAMPLES = {
    "expansion_hide": [(args, True, rows) for _, edits, args, rows in BODIES["expansion_hide"] if not edits],
    "life_named_result_push": [
        *(((node(kind), array(5), 0), True, array(5, 0)) for kind in (0, 2, 11, 18, 34, 36, 145)),
        *(((node(kind), array(5), 0), True, array(5)) for kind in (1, 3, 5, 7, 9, *range(12, 18), 35, 47, 52)),
        (([], array(5), 0), False, None),
        ((node(18), array(5), -1), False, None),
    ],
    "wchk_add_mdep": [(args, True, rows) for _, edits, args, rows in BODIES["wchk_add_mdep"] if not edits],
    "ws_push_unique_i32": [(args, True, rows) for _, edits, args, rows in BODIES["ws_push_unique_i32"] if not edits],
    "cg_ws_push_unique_res": [(args, rows is not None, rows) for _, edits, args, rows in BODIES["cg_ws_push_unique_res"]
                              if not edits],
}
# A type-correct change to the code of each function and the goal that it breaks.
CHANGES = {
    "expansion_hide": ("Target.execution", "the id", "2001210a2007410810fd17200a370300200641086a2107427f210a",
                       "427f210a2007410810fd17200a370300200641086a21072001210a"),
    "life_named_result_push": ("Target.execution", "the kind of names", "2003ac4211570d01", "2003ac4212570d01"),
    "wchk_add_mdep": ("visits", "compare the same column twice", "1741046a410410", "1741006a410410"),
    "ws_push_unique_i32": ("Target.execution", "the first element", "42002109", "42012109"),
    "cg_ws_push_unique_res": ("visits", "the test of the value", "0251450d00", "0252450d00"),
}


def check_dependency_push(folder, record):
    reject_wasm(folder, record, [
        ("skip source zero", "20014100480d00", "200141004c0d00"),
        ("overwrite the search copy", "200341086a2205", "200341046a2205"),
        ("write the source twice", "210620022107", "210620012107"),
        ("push the search copy", "2005410810fd17290000", "2003410810fd17290000"),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    check_evidence(folder, record)
    check_sources(folder)
    check_bodies(folder, record, BODIES[name])
    check_examples(folder, [(arguments(*args), allowed, result(rows) or "S.Fault{}") for args, allowed, rows in EXAMPLES[name]])
    goal, *change = CHANGES[name]
    reject_wasm(folder, record, [change], goal)
    if name == "wchk_add_mdep":
        check_dependency_push(folder, record)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder / "Module.wasm",
                    str(record["wasm"]["function_index"]), name], check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
