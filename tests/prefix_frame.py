"""Check the variable prefix query against changed source, conditions and Wasm.

Run python3 tests/prefix_frame.py PATH with a member receipt, proof
directory or batch module.json from a full -O2 proof.
"""
from concurrent.futures import ThreadPoolExecutor
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_wasm
from closed_terms import ClosedBook
from recursive_wasm import reject
from trusted import capture, contracts, kernel, syntax
from trusted.layout import audit_layout

NAME = "cc_variable_prefix_frame"


def source_changes(ir, root):
    """Name each part of the query whose change must not keep the same proof."""
    nodes = ir["nodes"]
    table = capture.ReadTable(nodes)

    def items(n):
        return list(capture.chain(table, n["first"]))

    def block(n, arm="right"):
        return items(nodes[n[arm]])

    bounds, probe, hit, result, select, publish, _ = block(nodes[root])
    getter = nodes[probe["right"]]
    answer, = block(hit)
    owned = nodes[select["left"]]
    size = nodes[owned["left"]]
    _, record = block(select)
    _, loop = block(record)
    _, scan, advance = block(loop)
    active, found = (nodes[scan["left"]][k] for k in ("left", "right"))
    either = nodes[found]
    direct, nested = nodes[either["left"]], nodes[either["right"]]
    classed, image = nodes[direct["left"]], nodes[nodes[direct["right"]]["left"]]
    success, stop = block(scan)
    kinds = nodes[record["left"]]
    struct = nodes[kinds["left"]]
    setter = items(publish)
    first, second = items(nested)
    assert nested["symbol"] == nodes[root]["symbol"]
    return [
        ("look up another memo slot", items(getter)[2], "integer", 16),
        ("take a cached false as a hit", nodes[nodes[hit["left"]]["right"]], "integer", 1),
        ("return the wrong cached answer", nodes[nodes[answer["first"]]["right"]], "integer", 1),
        ("start from true", nodes[result["right"]], "token", nodes[success["right"]]["token"]),
        ("query size class one", nodes[size["right"]], "integer", 1),
        ("open a root record", owned, "right", size["id"]),
        ("accept structs only", kinds, "right", struct["id"]),
        ("visit padding", scan, "left", found),
        ("ignore the padding test only", nodes[active], "integer", 38),
        ("accept a member of class two", nodes[classed["right"]], "integer", 2),
        ("skip the image query", either, "left", classed["id"]),
        ("accept an image member", direct, "right", image["id"]),
        ("skip the nested query", scan, "left", either["left"]),
        ("ask the nested query about the parent", first, "next", items(getter)[1]["id"]),
        ("call another query", nested, "symbol", size["symbol"]),
        ("record a miss as success", nodes[success["right"]], "token", nodes[result["right"]]["token"]),
        ("continue after a hit", stop, "kind", 35),
        ("leave another loop", stop, "symbol", root),
        ("advance to the member type", advance, "right", second["id"]),
        ("publish another memo slot", setter[2], "integer", 16),
        ("publish another key", setter[1], "symbol", result["symbol"]),
        ("skip the publication", select, "next", publish["next"]),
        ("skip the bounds test", nodes[bounds["left"]], "right", nodes[bounds["left"]]["left"]),
    ]


def source(folder):
    capture.replay_rows(folder)
    ir, root, body = checked_rows(folder)
    functions = body.evidence["functions"]
    entry = functions[0]
    assert (entry["function"], entry["walk"], entry["revision"]) == (NAME, [0, 4], 5)
    assert [f["function"] for f in capture.nested_queries(functions)] == ["cc_size_class", "cc_image_fields"]
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    book = (folder / "Proof.bendtt").read_text()
    tree = body.modules()["Capture.bend"]
    kernel.audit_tree(book, tree, functions)

    # A change may leave the supported shapes. If it still projects, neither
    # the original source bytes nor the checked theorem accept the new tree.
    def refused(f, *args):
        try:
            f(*args)
        except ValueError:
            return True
        return False

    changes = source_changes(ir, root)
    projected = 0
    for label, node, key, wrong in changes:
        prior = node[key]
        assert prior != wrong, label
        node[key] = wrong
        try:
            variant = capture.capture_root(ir, root)
            quote = variant.modules()["Capture.bend"]
        except ValueError:
            continue
        else:
            projected += 1
            assert quote != tree, label
            assert refused(kernel.audit_tree, book, quote, variant.evidence["functions"]), label
            assert refused(syntax.check_syntax, variant.evidence, variant.checked_rows, sources), label
        finally:
            node[key] = prior
    print(f"Rejected {len(changes)} source changes, {projected} of them after a valid projection")


def conditions(rules, source):
    contracts.parse_contracts(json.dumps(rules).encode(), source)
    changes = [(1, ["field", "p", "nodes"]), (2, ["field", "p", "types"]), (3, "p"),
               (4, ["containers", "kind", 8, 9, "first"]),
               (6, ["bit-set", "flags", 64]),
               (7, ["arrays", 8, "array_kind", 1, 2, "count", "element"])]
    for j, value in changes:
        altered = copy.deepcopy(rules)
        entry, = (r["requires"] for r in altered if r["function"] == NAME)
        assert entry[j] != value
        entry[j] = value
        try:
            contracts.parse_contracts(json.dumps(altered).encode(), source)
        except ValueError:
            continue
        raise AssertionError(f"accepted {value} in the entry condition")
    print("Rejected", len(changes), "inconsistent entry conditions")


# Bits 14 and 15 of each word hold the prefix answer, 1 for false and 2 for
# true. A zero word was never written, so that type was never queried.
CASES = {
    "nested": (True, [32771, 32771, 16385, 16387, 6]),
    "rooted": (False, [16387, 16387, 16385, 3, 2]),
    "skipped": (False, [16385, 0, 1, 0, 0]),
    "image": (False, [16386, 2, 1, 0, 2]),
    "stored": (False, [16384, 0, 0, 0, 0]),
    "cycle": None,
}


def examples(folder):
    """Give the interpreter a deep stack for the nested table queries."""
    limit, size = sys.getrecursionlimit(), threading.stack_size(1 << 29)
    sys.setrecursionlimit(200_000)
    try:
        with ThreadPoolExecutor(1) as pool:
            pool.submit(evaluate, folder).result()
    finally:
        sys.setrecursionlimit(limit)
        threading.stack_size(size)


def evaluate(folder):
    """Evaluate the condition, model and source on small concrete tables."""
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for file in folder.glob("*.bend"):
            shutil.copyfile(file, dest / file.name)
        shutil.copyfile(Path(__file__).with_name("prefix_cases.bend"), dest / "PrefixExamples.bend")
        run = subprocess.run(["bend", "PrefixExamples.bend", "-o", "Examples.bendtt"], cwd=dest,
                             capture_output=True, text=True)
        assert run.returncode == 0, (run.stdout + run.stderr)[-700:]
        book = ClosedBook((dest / "Examples.bendtt").read_text())

    def value(name, part):
        # Four nested queries on five rows still end within these limits.
        book.fuel = 30_000_000
        return book.quote(book.invoke(f"{name}__{part}", ())).pretty()

    for name, expected in CASES.items():
        assert value(name, "allowed") == f"S.Good{{S.Bit{{{expected is not None}{{}}}}}}", name
        model = value(name, "model")
        assert model == value(name, "source"), name
        if expected is None:
            assert model == "S.Fault{}", name
            continue
        answer, words = expected
        assert model.startswith(f"S.Good{{S.Pair{{S.Bit{{{answer}{{}}}}, "), name
        memos = "Nil{}"
        for word in reversed(words):
            memos = f"Con{{{word}n, {memos}}}"
        assert value(name, "memos") == memos, name
    print("Evaluated", len(CASES) - 1, "tables and one rejected cycle, with every memo write")


def links(target, signature, source, code, proof):
    root = target["function_index"]
    names = {f["name"]: f["function_index"] for f in target["callees"]}
    fold, image = target["nested"]
    assert target["recursive"] and target["calls"].count([root, 2]) == 1
    assert (fold, image) == (names["cc_size_class"], names["cc_image_fields"])
    assert target["calls"].count([names["cc_image_type"], 2]) == 1
    audit_layout(code, target, source["functions"])
    args = (proof, signature, source, NAME)
    kernel.audit_inputs(*args, target)
    kernel.audit_encoding(proof, code, target)
    kernel.audit_links(proof, code, target)
    for ids in ([image, fold], [fold], [image], []):
        reject("nested query", kernel.audit_inputs, *args, {**target, "nested": ids})
    calls = [[i, 3 if i == root else n] for i, n in target["calls"]]
    reject("recursive aggregate query binding", kernel.audit_links, proof, code, {**target, "calls": calls})
    for label in ("recursion", "backedge", f"backedge{fold}", f"return{fold}", f"direct{image}"):
        altered = proof.replace(f"Target_3a_{label} :", "other :")
        assert altered != proof
        try:
            kernel.audit_links(altered, code, target)
        except ValueError:
            continue
        raise AssertionError(f"accepted a proof without {label}")
    print("Rejected ten altered recursion, loop and nested query bindings")


def statements(receipt, source, proof, rules):
    bound = capture.walk_parameter(source["functions"][0])

    def audit(book):
        return kernel.exact_checks(book, receipt["signature"], receipt["wasm"], rules, None, bound)

    checked = audit(proof)
    count = 0
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        expected = f"{label} : {checked[name]} ="
        for old, new in (("Semantics_3a_rows x1", "Semantics_3a_rows x0"),
                         ("Semantics_3a_rows x0", "Semantics_3a_rows x1"),
                         ("Target_3a_recursion ", "Target_3a_fold__index ")):
            assert old in expected, (label, old)
            reject(f"unexpected {label} statement", audit, proof.replace(expected, expected.replace(old, new, 1)))
            count += 1
    print(f"Rejected {count} altered budgets and calls in the Wasm statements")


# Every changed body is valid Wasm. Each names the lemma that reads the
# changed instruction, and that lemma no longer holds for the new body.
WASM = {
    "PrefixProbe.execute": [
        ("read another memo slot", "41 0e 76 41 03 71", "41 10 76 41 03 71"),
    ],
    "PrefixDecide.class": [
        ("query size class one", "42 02 52 0d 00 20 00 20 01", "42 01 52 0d 00 20 00 20 01"),
    ],
    "PrefixDecide.rule": [
        ("skip the memo write of a root record", "10 91 01 0d 00", "10 91 01 0d 01"),
    ],
    "PrefixFlow.actual": [
        ("visit only padding", "83 42 00 52 0d 00", "83 42 00 51 0d 00"),
    ],
    "PrefixLeft.classified": [
        ("accept a member of class two", "42 01 52 0d 00", "42 02 52 0d 00"),
    ],
    "PrefixLeft.test": [
        ("query again after an accepted member", "10 ee 15 45 0d 01", "10 ee 15 45 0d 00"),
    ],
    "PrefixRight.returned": [
        ("take a false nested answer as true", "10 fe 15 45 0d 01", "10 fe 15 45 0d 00"),
    ],
    "PrefixOpen.compared": [
        ("reject an enum", "42 09 52 0d 01", "42 08 52 0d 01"),
    ],
}


def searches():
    """Both source readers reject a search whose fold would lose a value."""
    path = ROOT / "tests/cached_search.goose"

    def run(command, *args):
        result = subprocess.run([ROOT / "gooxedo", command, "--library", path, *args], capture_output=True, text=True)
        return result.returncode, result.stdout + result.stderr

    reasons = {"escape": "expected the cursor directly before its field loop", "noloop": "recursive call graph"}
    code, output = run("survey")
    assert code == 0 and "accepted 2/4" in output, output[-700:]
    for reason in reasons.values():
        assert output.count(reason) == 1, reason
    assert run("model", "plain")[0] == 0
    for name, reason in reasons.items():
        code, output = run("model", name)
        assert code != 0 and reason in output, (name, output[-700:])
    print("Accepted a cached field search and rejected an escaping cursor and a missing loop in both readers")


def wasm(folder, record):
    def run(item):
        reject_wasm(folder, record, item[1], goal=item[0], isolated=True)

    with ThreadPoolExecutor(2) as pool:
        list(pool.map(run, WASM.items()))


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_bytes())["functions"]
        member, = (f for f in members if f["function"] == NAME)
        folder /= f"function-{member['root']}"
    record = json.loads((folder / "receipt.json").read_bytes())
    assert (record["function"], record["verdict"]) == (NAME, kernel.VERDICT)
    assert record["wasm"]["optimization"] == 2
    evidence = json.loads((folder / "capture.json").read_bytes())
    code = (folder / "Module.wasm").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()
    source(folder)
    conditions(json.loads((folder / "contracts.json").read_bytes()), evidence)
    examples(folder)
    links(record["wasm"], record["signature"], evidence, code, proof)
    statements(record, evidence, proof, contracts.read_contracts(folder / "contracts.json", evidence))
    wasm(folder, record)


if __name__ == "__main__":
    check(sys.argv[1])
