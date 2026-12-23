"""Compare receiver queries on small Program tables in the model, source and optimized code.

A trial names a pair of tables and an entry key in a Bend file next to
this one. Its expected answer and memo writes come from the test, not
from any of the three interpreters.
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
from trusted import kernel, wasm
from trusted.layout import Reader, layout
from closed_terms import ClosedBook

VIEWS = ("model", "source", "machine")
MEMO = 23


def constructor(term):
    return term.name.removeprefix(".").rpartition("_3a_")[2]


def items(term):
    while constructor(term) == "Con":
        head, term = term.args
        yield head
    assert constructor(term) == "Nil"


def table(term):
    return [[cell.args[0] for cell in items(row)] for row in items(term)]


def expected(book, name, result):
    nodes, types, _, _ = book.quote(book.invoke(name, ())).args
    nodes, types = table(nodes), table(types)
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


def compare(folder, outcomes, views):
    # Quoting long rows and nested closures recurses once per field.
    sys.setrecursionlimit(100_000)
    text = (folder / "Cases.bendtt").read_text()
    parsed = {}
    wrong = []
    for view in views:
        for name, result in outcomes.items():
            # Parsed definitions carry over. Each trial has its own limits.
            book = ClosedBook(text)
            book.functions = parsed
            book.fuel = 10_000_000
            if observed(book, view, name) != expected(book, name, result):
                wrong.append([view, name])
    print(json.dumps(wrong))


def evaluate(cases, outcomes, work, label, files, changes={}, views=VIEWS):
    """List the trials where a view differs from the expected result."""
    folder = work / label.replace(" ", "_")
    folder.mkdir()
    for file in [*(ROOT / "src").glob("*.bend"), *files, ROOT / "tests/ReceiverTables.bend"]:
        shutil.copyfile(file, folder / file.name)
    for name, text in changes.items():
        (folder / name).write_text(text)
    # A caller of the same query gives its own file by its full path.
    shutil.copyfile(ROOT / "tests" / cases, folder / "Cases.bend")
    subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], cwd=folder, check=True)
    result = subprocess.run([sys.executable, __file__, folder, *views], check=True, capture_output=True,
                            input=json.dumps(outcomes).encode())
    return json.loads(result.stdout)


def replace(text, before, after):
    assert text.count(before) == 1, (before, text.count(before))
    return text.replace(before, after)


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


def machine_changes(folder, target, program, variants):
    """Re-encode valid bodies of the root, labelled "", or its query."""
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
    for label, index, old, new, names in variants(query):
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


def links(folder, work, target):
    """The kernel book, the module and its decoded call bindings."""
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
    return book, raw, calls, callees, query


def reject_links(raw, changes):
    """Each changed book or binding must fail the kernel audit."""
    for position, (text, wrong) in enumerate(changes):
        try:
            kernel.audit_links(text, raw, wrong)
        except ValueError:
            continue
        raise AssertionError(f"accepted changed loop or query binding {position}")
    print("Rejected", len(changes), "changed loop and query bindings")


def check_changes(cases, outcomes, folder, changes, variants, bindings):
    """Run every trial on the original, then require each change to fail its trials.

    A trial without an answer can use up a whole budget. Only the
    original runs those.
    """
    answered = {name: result for name, result in outcomes.items() if result is not None}
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        text, program, files = program_files(folder, work / "base")
        changes = changes | machine_changes(folder, text, program, variants)
        bindings(folder, work, text)
        with ThreadPoolExecutor(3) as pool:
            first = pool.submit(evaluate, cases, outcomes, work, "original", files)
            trials = {label: pool.submit(evaluate, cases, answered, work, label, files, edits, (view,))
                      for label, (view, edits, _) in changes.items()}
            assert not first.result(), first.result()
            for label, trial in trials.items():
                assert {n for _, n in trial.result()} == changes[label][2], (label, trial.result())
    print("Checked", len(outcomes), "receiver trials in three interpreters, rejected", len(changes),
          "changed projections")


if __name__ == "__main__":
    compare(Path(sys.argv[1]), json.load(sys.stdin), sys.argv[2:])
