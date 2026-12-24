"""Exercise a lookup behind the update of the type index and reject changed callers."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from trusted import kernel, wasm
from trusted.layout import Reader
from type_index import GROW, SCAN, SMALL

TESTS = Path(__file__).resolve().parent


def source(folder):
    ir, root, _ = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]

    def below(i):
        while i in nodes:
            yield nodes[i]
            for k in ("left", "right", "first"):
                yield from below(nodes[i][k])
            i = nodes[i]["next"]

    own = list(below(nodes[root]["right"]))
    update, = (n for n in own if n["kind"] == 20 and tokens[n["token"]]["text"] == "type_index_sync")
    hashed, = (n for n in own if n["kind"] == 20 and tokens[n["token"]]["text"] == "type_hash")
    number = nodes[nodes[hashed["first"]]["next"]]
    receiver = nodes[update["first"]]
    reject_ir(ir, root, [
        # The update gets the record of the caller and nothing else.
        (receiver, "symbol", number["symbol"]), (receiver, "next", number["id"]), (update, "first", number["id"]),
        # It is one of the known calls, and it stays the first statement.
        (update, "symbol", hashed["symbol"]), (update, "kind", 12),
    ])


FIND = "return s.heads[h & (s.heads.len - 1)].head;"
CALLERS = [
    (f"sync(s); {FIND}", True), (f"sync(s); sync(s); {FIND}", True), (f"let id = h * 3; sync(s); {FIND}", True),
    # A borrowed row is the row at its index in the current table.
    ("let row: const Bucket& = s.heads[0]; sync(s); return row.head;", True),
    ("let row: const Bucket& = s.heads[0]; let head = row.head; sync(s); return head;", True),
    # The caller itself changes nothing.
    (f"sync(s); s.done = 0; {FIND}", False), (f"s.done = 0; sync(s); {FIND}", False),
    (f"sync(s); s.heads.clear(); {FIND}", False), (f"sync(s); s.heads[0].head = 1; {FIND}", False),
    (f"sync(s); link(s, h); {FIND}", False),
]


def callers():
    models = {}
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "callers.goose"
        for body, legal in CALLERS:
            path.write_text(f"{SMALL}fn sync(s: State&) {{ {GROW + SCAN} }}\n"
                            f"fn find(s: State&, h: i64) -> i64 {{ {body} }}\n")
            run = subprocess.run([TESTS.parent / "gooxedo", "model", "--library", path, "find"],
                                 capture_output=True, text=True)
            if "Traceback" in run.stderr or "goosew failed" in run.stderr or (run.returncode == 0) != legal:
                raise AssertionError(f"{body}: {run.stdout[-300:]}{run.stderr[-600:]}")
            if run.returncode == 0:
                models[body] = run.stdout
    assert len(set(models.values())) == len(models)
    print("Rejected", len(CALLERS) - len(models), "callers and distinguished", len(models))


def numbering():
    """A helper that the rebuild called first keeps its slots. Arguments of a later call must not read them."""
    helper = SMALL.replace("return s.rows[id];", "return sub(s.rows[id], id);")
    count = 24
    params = "".join(f", a{i}: i64" for i in range(count))
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "numbering.goose"
        verdicts = []
        for i in range(1, count - 1):
            path.write_text(f"fn sub(a: i64, b: i64) -> i64 {{ return a ^ b; }}\n{helper}"
                            f"fn sync(s: State&) {{ {GROW + SCAN} }}\n"
                            f"fn find(s: State&{params}) -> i64 {{ sync(s); return s.heads[sub(a{i + 1}, a{i}) & 1].head; }}\n")
            run = subprocess.run([TESTS.parent / "gooxedo", "model", "--library", path, "find"],
                                 capture_output=True, text=True)
            assert run.returncode == 0 or "an argument reads a slot that the call binds" in run.stderr, run.stderr[-600:]
            verdicts.append(run.returncode)
    # One of the calls reads its own first parameter as the second argument.
    assert verdicts.count(1) == 1, verdicts
    print("Rejected the one call among", len(verdicts), "that would read a slot of its callee")


def signature(folder, receipt):
    """The kernel derives the roles of the tables again from the archived rows."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        if change:
            change(cap["functions"], sig)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], json.loads(json.dumps(receipt["wasm"])))

    def holder(functions):
        entry, = (f for f in functions if "extent" in f)
        return entry

    audit()
    changes = [
        ("no roles", lambda f, s: (f[0].pop("rebuild"), s.pop("rebuild"))),
        ("roles missing from the receipt", lambda f, s: s.pop("rebuild")),
        ("roles missing from the caller", lambda f, s: f[0].pop("rebuild")),
        ("roles missing from the update", lambda f, s: holder(f).pop("rebuild")),
        ("other roles in the update", lambda f, s: holder(f)["rebuild"].update(table=17, rows=16)),
        ("no loop bound", lambda f, s: holder(f).pop("extent")),
        ("a loop in the caller", lambda f, s: f[0].update(extent=holder(f)["extent"])),
        ("an update with a result", lambda f, s: holder(f).update(results=[5])),
        ("a caller without a result", lambda f, s: f[0].update(results=[])),
        ("a caller with another result", lambda f, s: f[0].update(results=[1])),
        ("a caller that writes", lambda f, s: f[0].update(rewrites=[16, 17])),
        ("a constant record", lambda f, s: f[0]["projected"].update(name="const Program&")),
    ]
    for label, change in changes:
        try:
            audit(change)
        except (KeyError, ValueError, IndexError):
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the caller's record")


def bodies(folder, receipt):
    """Run small callers made of the code in Module.wasm, on an index that is already up to date."""
    target = receipt["wasm"]
    body = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"] - 1].hex()
    call = "200010b501"
    header = "200041f60210fd1741c4006a410410fd17410410fd17280200411810fd17"
    assert body.count(call) == 1 and body.count(header) == 2
    enter, rest = body.split(call)
    first, middle, last = rest.split(header)
    count = "200041cc006a"
    inputs = "[[0n,0n,0n,0n,0n]],[[5n,6n]],[[7n,8n]],1n,0n,0n,0n,0n,0n"
    cases = [
        ("lookup", body, True),
        ("header kept over the update",
         enter + header + "2109" + call + first + "2009" + middle + header + last, False),
        ("header taken again", enter + header + "2109" + call + first + header + middle + header + last, True),
        ("rows kept over the update",
         enter + header + "22092903002107" + call + first + header + "2109" + last.replace("2109", "", 1), False),
        ("store behind the update", enter + call + count + "4200370300" + rest, False),
        ("store before the update", enter + count + "4200370300" + call + rest, False),
        ("no update", enter + rest, True),
        ("two updates", enter + call + call + rest, True),
    ]
    arities = dict(target["calls"])
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S", "import ./Signed.bend as Z",
             "import ./Target.bend as Target"]
    for i, (_, code, _) in enumerate(cases):
        quoted = wasm.Body.read(Reader(bytes.fromhex(code) + b"\x0b"), arities.get, [], None, False).declaration(None)
        quoted = re.sub(r"\bcode(\w*)\(\)", rf"body{i}\1()", quoted.split("law encoding")[0])
        terms += [re.sub(r"\bcallee(\d+)\(\)", r"Target.callee\1()", quoted),
                  f"def answer{i}() -> S.Value:\n"
                  f"  S.first(W.run_rebuilt(body{i}(),Target.inputs({inputs},0n,0n,0n,0n,0n,0n,0n),64n,[[0n]]))\n"]
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Target.bend"
        path.write_text(path.read_text().split("law linkage:")[0])
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        sys.setrecursionlimit(100000)
        text = (case / "Cases.bendtt").read_text()
        for i, (label, _, legal) in enumerate(cases):
            book = ClosedBook(text)
            value = book.quote(book.invoke(f"answer{i}", ())).pretty()
            assert value == ("S.Good{S.Word{5n}}" if legal else "S.Fault{}"), (label, value)
    print("Interpreted", len(cases), "callers")


# Every changed body still validates. Its first failing lemma is the goal.
CHANGES = {
    "head_code": [("another record", "200010b501", "410010b501")],
    "hashes": [("exchanged fields", "2001200220032004", "2002200120032004")],
    "looked": [("bucket mask", "42017d83", "42027d83"), ("bounds check", "20885a0440", "2088590440"),
               ("tail for head", "29030021060c00", "29030821060c00")],
}


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    source(folder)
    signature(folder, receipt)
    callers()
    numbering()
    bodies(folder, receipt)
    subprocess.run(["node", TESTS / "type_index.mjs", folder], check=True)
    with ThreadPoolExecutor(3) as pool:
        for run in [pool.submit(reject_wasm, folder, receipt, cases, f"BACKEND.{goal}", isolated=True)
                    for goal, cases in CHANGES.items()]:
            run.result()


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
