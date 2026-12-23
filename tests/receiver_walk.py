"""Run a cache-writing table walk through its model, its captured source and its optimized code.

Run python3 tests/receiver_walk.py path/to/goals. The folder comes from
gooxedo goals for cg_frame_owner with --wasm -O2. The walk queries
cg_byte_record on every visit, and that query can write a memo before the
next link is loaded. This checks selected tables, not a general theorem.
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel, syntax, wasm
from trusted.layout import Reader, layout
from changes import checked_rows, reject_ir
from closed_terms import ClosedBook

NAME = "cg_frame_owner"
VIEWS = ("model", "source", "machine")
MEMO = 23


def outcomes():
    """The answer and the memos written to structs, from an independent reading of the source."""
    no = lambda i: (i, (i + 1) << 16 | 1)
    return {
        "chain": (True, [no(13), no(14)]),
        "exhausted": (False, [no(13)]),
        "negative": (False, [no(13)]),
        "skipped": (False, [no(13)]),
        "missing": None,
        "frozen": (True, []),
        "cycle": None,
        "scalar": (False, []),
        "outside": (False, []),
    }


def constructor(term):
    return term.name.removeprefix(".").rpartition("_3a_")[2]


def items(term):
    while constructor(term) == "Con":
        head, term = term.args
        yield head
    assert constructor(term) == "Nil"


def table(term):
    return [[cell.args[0] for cell in items(row)] for row in items(term)]


def expected(book, name):
    nodes, types, _, _ = book.quote(book.invoke(name, ())).args
    nodes, types = table(nodes), table(types)
    result = outcomes()[name]
    if result is None:
        return None
    answer, writes = result
    for i, value in writes:
        types[i][MEMO] = value
    return answer, nodes, types


def observed(book, view, name):
    result = book.quote(book.invoke(view, (book.invoke(name, ()),)))
    if constructor(result) == "Fault":
        return None
    pair, = result.args
    bit, record = pair.args
    fields = {}
    while constructor(record) == "Field":
        key, value, record = record.args
        fields[key.args[0]] = table(value.args[0])
    assert set(fields) == {4, 5} and constructor(record) == "EmptyRecord"
    return constructor(bit.args[0]) == "True", fields[4], fields[5]


def compare(folder, *views):
    # Quoting long rows and nested closures recurses once per field.
    sys.setrecursionlimit(100_000)
    text = (folder / "Cases.bendtt").read_text()
    wrong = []
    for view in views:
        for name in outcomes():
            book = ClosedBook(text)
            book.fuel = 10_000_000
            if observed(book, view, name) != expected(book, name):
                wrong.append([view, name])
    print(json.dumps(wrong))


def evaluate(work, label, files, changes={}, views=VIEWS):
    """List the trials where a view differs from the expected result."""
    folder = work / label.replace(" ", "_")
    folder.mkdir()
    for file in [*(ROOT / "src").glob("*.bend"), *files]:
        shutil.copyfile(file, folder / file.name)
    for name, text in changes.items():
        (folder / name).write_text(text)
    shutil.copyfile(ROOT / "tests/ReceiverWalk.bend", folder / "Cases.bend")
    subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], cwd=folder, check=True)
    result = subprocess.run([sys.executable, __file__, "--compare", folder, *views], check=True, capture_output=True)
    return json.loads(result.stdout)


def replace(text, before, after):
    assert text.count(before) == 1, (before, text.count(before))
    return text.replace(before, after)


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    entry = body.evidence["functions"][0]
    assert entry["function"] == NAME and entry["walk"] == [0, 4]
    walk = entry["receiver_walk"]
    nodes = ir["nodes"]
    loop = nodes[walk["loop"]]
    guard, step = capture.chain(capture.ReadTable(nodes), nodes[loop["right"]]["first"])
    choice, link = nodes[guard["left"]], nodes[step["right"]]
    query, tail = nodes[choice["left"]], nodes[choice["right"]]
    receiver = nodes[query["first"]]
    index = nodes[link["left"]]
    inner = nodes[index["right"]]
    exit_ = nodes[nodes[guard["right"]]["first"]]
    reject_ir(ir, root, [
        (guard, "next", -1), (guard, "third", exit_["id"]), (guard, "captures", root), (guard, "type_id", 1),
        (choice, "integer", 52), (nodes[guard["right"]], "next", step["id"]), (exit_, "kind", 34),
        (step, "integer", 37), (step, "next", guard["id"]), (nodes[step["left"]], "symbol", receiver["symbol"]),
        (link, "type_id", 5), (index, "right", tail["right"]), (inner, "type_id", 4),
        (nodes[nodes[inner["left"]]["right"]], "symbol", receiver["symbol"]),
        (receiver, "type_id", 5), (nodes[receiver["next"]], "type_id", 4),
    ])
    sources = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    return body


def projections(body, folder):
    """Changed projections and models that still have the original types."""
    entry = body.evidence["functions"][0]
    state, answer = (f"G.Second{{G.Name{{{entry['receiver_walk'][k]}n}}}}" for k in ("state", "answer"))
    source = (folder / "Capture.bend").read_text()
    # The query's result is bound by the exit and then by the step.
    head, found, step = source.split(f"G.Let{{0n, {answer}, ")
    lost = f"G.Let{{0n, {state}, "
    kept = f"G.Let{{0n, {answer}, "
    model = (folder / "Model.bend").read_text()
    links = "S.apply(~S.column, S.member(v4, 5n), S.apply(~S.pair, v2, S.word(16n)))"
    assert model.count(links) == 2
    return {
        "source loses the write on exit": ("source", {"Capture.bend": head + lost + found + kept + step},
                                           {"negative"}),
        "source loses the write on a step": ("source", {"Capture.bend": head + kept + found + lost + step},
                                             {"chain", "exhausted", "skipped"}),
        "model loses the write on exit": ("model", {"Model.bend": replace(
            model, "S.apply(~S.pair, S.bit(False{}), v4)", "S.apply(~S.pair, S.bit(False{}), v0)")},
            {"negative"}),
        "model loses the write on a step": ("model", {"Model.bend": replace(
            model, "walk(n, v4, v1, next, ", "walk(n, v0, v1, next, ")}, {"chain", "exhausted", "skipped"}),
        "model keeps a stale cursor": ("model", {"Model.bend": replace(
            model, "walk(n, v4, v1, next, ", "walk(n, v4, v1, v2, ")}, {"chain", "exhausted", "skipped", "frozen"}),
        "model evaluates the skipped tail": ("model", {"Model.bend": replace(
            model, "S.choose(S.first(v3), S.apply(~S.pair, S.bit(True{}), v4), ",
            "S.choose(S.binary(S.And{}, S.Exact{}, S.seq(" + links + ", S.bit(False{})), S.first(v3)), "
            "S.apply(~S.pair, S.bit(True{}), v4), ")}, {"skipped"}),
    }


def machine_changes(folder, target, program):
    """Re-encode valid bodies with a wrong step, exit or stored memo."""
    raw = (folder / "Module.wasm").read_bytes()
    module = layout(raw)
    arities = {int(a) + 128 * int(b): int(n) for a, b, n in
               re.findall(r"E\.Link\{W\.Groups\{(\d+)n, (\d+)n\}, (\d+)n,", target)}

    def body(label):
        encoded, = re.findall(rf"^law encoding{label}:\n  \{{E\.bytes\(\w+\(\)\) == \[([^]]*)\]", target, re.M)
        return bytes(int(n.strip(" n")) for n in encoded.split(","))

    query, = map(int, re.findall(r"^def query_body\(\) -> W\.Code:\n  callee(\d+)\(\)", target, re.M))
    reader, _, _ = module.body(query)
    assert reader.data[reader.i:] == body(query)
    changes = {}
    for label, index, old, new, names in [
        # The final local.set of the loop stores the next cursor.
        ("machine keeps a stale cursor", "", "2802 00ac 2109 0c00", "2802 00ac 210c 0c00",
         {"chain", "exhausted", "skipped", "frozen"}),
        # A true answer must leave before the caller loads the tail.
        ("machine evaluates the skipped tail", "", "10a013 047f 4101 05", "10a013 047f 4100 05", {"skipped"}),
        # The call passes the live cursor. The first type is a stale one.
        ("machine queries the first type", "", "2000 2009 10a013", "2000 2001 10a013", {"chain", "skipped"}),
        # The miss forwards false to the setter with predicate zero.
        ("machine stores another memo", query, "0b0b 2000 2001 4200 4100 109f13", "0b0b 2000 2001 4201 4100 109f13",
         {"chain", "exhausted", "negative", "skipped"}),
    ]:
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        original = body(index)
        assert original.count(before) == 1 and raw.count(original) == 1, (label, original.count(before))
        changed = original.replace(before, after)
        subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                       input=raw.replace(original, changed), check=True)

        def quote(data):
            text = wasm.Body.read(Reader(data), arities.get, []).code
            return text.replace(f"callee{index}()", f"return{index}()") if index else text

        changes[label] = ("machine", {"Target.bend": replace(program, quote(original), quote(changed))}, names)
    return changes


def bindings(folder, work, target):
    """The kernel terms must name the same loops, query and calls as the module."""
    case = work / "links"
    case.mkdir()
    for file in [*(ROOT / "src").glob("*.bend"), folder / "Capture.bend", folder / "Model.bend"]:
        shutil.copyfile(file, case / file.name)
    (case / "Target.bend").write_text(target.partition("law execution:")[0])
    # The kernel names carry their module only when another module imports it.
    (case / "Links.bend").write_text("import ./Target.bend as Target\n")
    subprocess.run(["bend", "Links.bend", "-o", "Links.bendtt"], cwd=case, check=True)
    book = (case / "Links.bendtt").read_text()
    raw = (folder / "Module.wasm").read_bytes()
    calls = [[int(a) + 128 * int(b), int(n)] for a, b, n in
             re.findall(r"E\.Link\{W\.Groups\{(\d+)n, (\d+)n\}, (\d+)n,", target)]
    query, = map(int, re.findall(r"^def query_body\(\) -> W\.Code:\n  callee(\d+)\(\)", target, re.M))
    module = layout(raw)
    callees = []
    for i in dict.fromkeys(i for i, _ in calls):
        _, (params, results), entry = module.body(i)
        callees.append(dict(entry, function_index=i, parameters=["i64" if t == 0x7e else "i32" for t in params],
                            results=["bool"] if results == b"\x7f" else ["i64"]))
    root = dict(function_index=-1, parameters=["i32", "i64"], results=["bool"], calls=calls, callees=callees,
                index_encoding="uleb2", nested=[query], cursor=True)
    kernel.audit_links(book, raw, root)
    leaf = next(i for i, _ in calls if i != query)
    changes = [(book, {k: v for k, v in root.items() if k != "cursor"}), (book, dict(root, cursor=1)),
               (book, dict(root, scan=query)), (book, dict(root, results=["i64"])),
               (book, dict(root, nested=[leaf])), (book, dict(root, nested=[query, leaf])),
               (book, {k: v for k, v in root.items() if k != "nested"}), (book, dict(root, calls=calls[1:]))]
    for name in ("cursor__loop", f"field__loop{query}", "queries"):
        assert f"\nTarget_3a_{name} : " in book
        changes.append((book.replace(f"\nTarget_3a_{name} : ", f"\nTarget_3a_other_{name} : "), root))
    for text, wrong in changes:
        try:
            kernel.audit_links(text, raw, wrong)
        except ValueError:
            continue
        raise AssertionError("accepted a changed loop or query binding")
    print("Rejected", len(changes), "changed loop and query bindings")


def guarded_source(selfhost, work):
    """Copy the compiler with a query before the walk.

    The model then holds two bindings of the receiver when the loop starts.
    The query answers false on every trial, so the expected results stay.
    """
    source = work / "selfhost"
    shutil.copytree(selfhost, source)
    (work / "native").symlink_to(Path(selfhost).resolve().parent / "native")
    path = source / "codegen.goose"
    text = path.read_text()
    head, tail = text.split(f"fn {NAME}(", 1)
    entry = "    var current = id;\n"
    path.write_text(head + f"fn {NAME}(" +
                    tail.replace(entry, "    if cg_byte_record(p, id) { return false; }\n" + entry, 1))
    assert path.read_text() != text
    return source


def program_files(folder, base):
    """Keep only the program and its bindings.

    A changed body is quoted from its own bytes. The original encoding and
    call laws would reject it before it runs, so leave them out.
    """
    base.mkdir()
    for file in folder.glob("*.bend"):
        shutil.copyfile(file, base / file.name)
    text = (base / "Target.bend").read_text()
    program = re.sub(r"^law encoding\d*:\n.*?^def encoding\d*\(\):\n  \{==\}\n", "",
                     text.partition("law linkage:")[0], flags=re.M | re.S)
    (base / "Target.bend").write_text(program)
    return text, program, list(base.glob("*.bend"))


def check_guarded(folder):
    """Check the walk after a query, from the goals of guarded_source."""
    folder = Path(folder)
    capture.replay_rows(folder)
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        _, _, files = program_files(folder, work / "base")
        wrong = evaluate(work, "guarded", files)
        assert not wrong, wrong
    print("Checked a receiver walk that starts after another query")


def check(folder):
    folder = Path(folder)
    capture.replay_rows(folder)
    body = source_changes(folder)
    changes = projections(body, folder)
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        text, program, files = program_files(folder, work / "base")
        changes |= machine_changes(folder, text, program)
        bindings(folder, work, text)
        with ThreadPoolExecutor(3) as pool:
            first = pool.submit(evaluate, work, "original", files)
            trials = {label: pool.submit(evaluate, work, label, files, edits, (view,))
                      for label, (view, edits, _) in changes.items()}
            assert not first.result(), first.result()
            for label, trial in trials.items():
                assert {n for _, n in trial.result()} == changes[label][2], (label, trial.result())
        print("Checked", len(outcomes()), "receiver walks in three interpreters, rejected", len(changes),
              "changed projections")


if __name__ == "__main__":
    if sys.argv[1] == "--compare":
        compare(Path(sys.argv[2]), *sys.argv[3:])
    else:
        check(sys.argv[1])
