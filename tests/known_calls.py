"""Calls that use the called function's own proof, and forged versions of such proofs."""
from concurrent.futures import ThreadPoolExecutor
import contextlib
import copy
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel, modulecheck
from trusted.capture import behind_rows, capture_root
from wasm_functions import load_gooxedo

SOURCE, PLAN = ROOT / "examples/known/calls.goose", ROOT / "examples/known/plan.json"
# The compiler functions that are proved this way. tests/wasm_functions.py
# runs them in the engine, together with the callees' real code.
COMPILER = {"cg_fill_each", "type_linear_tracked", "type_linear_emptyable", "type_linear_pointee"}


def command(*args):
    # These proofs are small, so several fit beside each other.
    return subprocess.run([ROOT / "gooxedo", *args], capture_output=True, text=True, env={**os.environ, "GOOXEDO_JOBS": "3"})


def prove():
    """Prove the whole example. Return its archive and members."""
    done = command("batch", SOURCE, PLAN, "--wasm", "-O2", "--check-group")
    assert done.returncode == 0, done.stdout + done.stderr
    assert "4 callers use their callee's own proof instead of its body." in done.stdout, done.stdout
    archive = Path(next(line for line in done.stdout.splitlines() if line.endswith("module.json")))
    members = {}
    for item in json.loads(archive.read_text())["functions"]:
        folder = archive.parent / f"function-{item['root']}"
        members[item["function"]] = folder, item["root"]
    return archive, members


def replay(archive):
    done = command("replay", archive, "--check-group")
    assert done.returncode == 0, done.stdout + done.stderr


def load(folder):
    return json.loads((folder / "receipt.json").read_text()), json.loads((folder / "capture.json").read_text())


def refused(name, message, action):
    try:
        action()
    except ValueError as error:
        assert message in str(error), f"{name}: {error}"
    else:
        raise AssertionError(f"accepted a forged proof: {name}")


def pairs(members):
    """Change one of two valid proofs, so that the caller's proof says something else than the callee's."""
    roots = {name: root for name, (_, root) in members.items()}
    proofs = {root: load(folder) for folder, root in members.values()}
    assert modulecheck.match_known(proofs) == 3
    caller, callee = roots["mark_both"], roots["mark"]
    called = lambda p: next(f for f in p[caller][1]["functions"] if "known" in f)
    needs = lambda p: next(c for c in p[caller][0]["wasm"]["callees"] if "known" in c)["known"]
    record = lambda p: called(p)["projected"]["observed"]

    def put(find, key, value):
        return lambda p: find(p).__setitem__(key, value)
    receipt, code = lambda p: p[callee][0], lambda p: p[callee][0]["wasm"]
    differs = "differs from its proof in"
    changes = {
        "no proof of the callee": ("has no member proof", lambda p: p.pop(callee)),
        "partial proof": ("incomplete proof", put(receipt, "partial", True)),
        "assumed callee": ("incomplete proof", put(receipt, "assumes", ["x"])),
        "callee read by another rule": ("the reading of", put(receipt, "general", True)),
        "caller names another rule": ("the reading of", lambda p: p[caller][1]["known"][0].__setitem__(1, True)),
        "proof of the source only": ("the proof mode of", lambda p: p[callee][0].pop("wasm")),
        "code of another function": ("the compiled call of", put(code, "function_index", 5)),
        "more room": (differs, put(needs, "room", 10)),
        "more stack": (differs, put(needs, "stack", 40)),
        "another channel": (differs, put(needs, "channels", True)),
        "a field less": (differs, put(needs, "keys", [0, 1, 2])),
        "another place": (differs, put(needs, "offsets", [0, 8, 16, 24])),
        "more rows": (differs, put(needs, "rows", [0, 0, 0, 1])),
        "a module variable": (differs, lambda p: called(p)["known"].update(flags=[3])),
        "a field not read": (differs, lambda p: called(p)["known"]["keys"][0].__setitem__(1, [0, 1, 2])),
        "another argument": (differs, put(called, "params", [16, 6, 5])),
        "a result": (differs, put(called, "results", [5])),
        "another type of field": (differs, lambda p: record(p)[0].update(type=6)),
        "constant data": ("assumes more than a call can state", put(code, "static_data", {})),
        "another assumption": ("assumes more than a call can state", put(code, "frame_limit", 3)),
        "a conditional statement": ("for all inputs", lambda p: (p[caller][0].update(partial=True),
                                                                 p[callee][0]["checks"].update(execution="Requires_3a_entry"))),
        "a cycle": ("rests on itself", lambda p: p[callee][1]["functions"].append({"root": caller, "function": "mark_both"})),
    }
    for name, (message, change) in changes.items():
        forged = copy.deepcopy(proofs)
        change(forged)
        refused(name, message, lambda: modulecheck.match_known(forged))
    return len(changes)


def receipts(members, work):
    """Change the parts of one finished proof, so that they no longer belong together."""
    folder, _ = members["mark_both"]
    receipt, capture = load(folder)
    proof, source = (folder / "Proof.bendtt").read_text(), (folder / "Capture.bend").read_text()
    index = next(c["function_index"] for c in receipt["wasm"]["callees"] if "known" in c)
    body = re.search(rf"^Target_3a_callee{index} : Wasm_3a_Code =\n(  .*)$", proof, re.M)[1]
    keep = lambda *_: None

    def target(change):
        return dict(target=lambda w: change(next(c for c in w["callees"] if "known" in c)["known"]))

    def stated(change):
        return dict(capture=lambda c: change(next(f for f in c["functions"] if "known" in f)["known"]))

    changes = {
        "nothing": {},
        "room": target(lambda n: n.update(room=1)),
        "stack": target(lambda n: n.update(stack=48)),
        "rows": target(lambda n: n.update(rows=[0, 0, 0, 1])),
        "keys": target(lambda n: n.update(keys=[0, 1, 2])),
        "offsets": target(lambda n: n.update(offsets=[0, 8, 16, 24])),
        "runtime assumption left out": target(lambda n: n.update(channels=True)),
        "nothing needed": target(lambda n: n.clear()),
        "more needed": target(lambda n: n.update(x=1)),
        "form of the answer": stated(lambda k: k.update(shape="S.Part{0n, S.Numeral{}, S.Nothing{}}")),
        "changed fields": stated(lambda k: k.update(changes=[0, 1])),
        "place of the answers": stated(lambda k: k.update(answers=8001)),
        "a flag": stated(lambda k: k.update(flags=[1])),
        "fields read": stated(lambda k: k["keys"][0].__setitem__(1, [0, 1, 3])),
        "no changed record": stated(lambda k: k.pop("written")),
        "other answers": dict(capture=lambda c: c["known"][0].__setitem__(2, 8001)),
        "unlisted answers": dict(capture=lambda c: c.pop("known")),
        "an unknown rule": dict(capture=lambda c: c["known"][0].__setitem__(1, 1)),
        "a change left out": dict(source=("G.Let{4n, G.Share{G.Update{4n, 1n, G.Member{8n, 1n}}}, ", "", "}}}}}}\n\ndef tree", "}}}}}\n\ndef tree")),
        "a change of another field": dict(source=("G.Update{4n, 1n, G.Member{8n, 1n}}", "G.Update{4n, 1n, G.Member{8n, 0n}}")),
        "an old field": dict(source=("G.Update{4n, 1n, G.Member{8n, 1n}}", "G.Update{4n, 1n, G.Member{4n, 1n}}")),
        "answers of another function": dict(source=("8000n}", "8001n}")),
        "an empty body": dict(proof=(body, "  (.Wasm_3a_End, ())")),
        "a fixed list of answers": dict(proof=("(.Wasm_3a_AnswersAt, ", "(.Wasm_3a_SetAt, ")),
    }

    def audit(item):
        name, change = item
        with tempfile.TemporaryDirectory(dir=work) as directory:
            case = Path(directory) / "case"
            shutil.copytree(folder, case)
            wasm, evidence, texts = copy.deepcopy(receipt["wasm"]), copy.deepcopy(capture), {"source": source, "proof": proof}
            change.get("target", keep)(wasm)
            change.get("capture", keep)(evidence)
            for part, text in texts.items():
                swaps = change.get(part, ())
                for old, new in zip(swaps[::2], swaps[1::2]):
                    assert old in text, f"{name}: {old} not found"
                    text = text.replace(old, new)
                texts[part] = text
            (case / "capture.json").write_text(json.dumps(evidence))
            (case / "Capture.bend").write_text(texts["source"])
            (case / "Proof.bendtt").write_text(texts["proof"])
            check = lambda: kernel.audit(case, wasm, receipt["signature"], receipt["function"], receipt.get("contracts"), receipt.get("returns"), pin=True)
            if name == "nothing":
                check()
                return
            try:
                check()
            except (ValueError, KeyError, TypeError, IndexError, StopIteration, AssertionError):
                return
            raise AssertionError(f"accepted a forged receipt: {name}")

    with ThreadPoolExecutor(2) as pool:
        list(pool.map(audit, changes.items()))
    return len(changes) - 1


REFUSED = """struct Row { key: i64 }
root struct Book { count: i64, other: i64, rows: Row[>..], places: i64[>..] }
fn next(i: i64) -> i64 { return i & 7; }
fn twice(i: i64) -> i64 { return next(i) ^ next(i + 1); }
recursive fn first(b: const Book&, i: i64) -> const Row& { return b.rows[i]; }
fn key(b: const Book&) -> i64 { if b.rows.len == 0 { return 0; } return first(b, 0).key; }
recursive fn down(b: const Book&, i: i64) -> i64 { if i <= 0 { return b.count; } return down(b, i - 1); }
recursive fn put(b: Book&, c: const Book&, i: i64) { if i > 0 { b.count = 3; b.other = c.count; } }
fn both(b: Book&) { put(b, b, 1); }
enum Shape { Wrap { row: Row }, Nothing }
struct Part { shape: Shape }
struct Outer { count: i64, last: i64, parts: Part[>..] }
recursive fn within(o: Outer&, r: const Row&, i: i64) { if i > 0 { o.count = 7; o.last = r.key; } }
fn enclosed(o: Outer&, r: const Row&) { within(o, r, 1); }
recursive fn spelled(b: Book&, text: const u8[:], i: i64) { if i > 0 { b.count = 7; b.other = text.len; } }
fn viewed(b: Book&, text: const u8[:]) { spelled(b, text, 1); }
recursive fn pick(b: const Book&, i: i64) -> i64 { return b.places[i]; }
fn at(b: const Book&, i: i64) -> const Row& { if pick(b, i) == 3 { return b.rows[0]; } return b.rows[i]; }
fn total(b: const Book&, i: i64) -> i64 { return at(b, i).key; }
fn main() {
    var b = Book { count: 1, other: 0, rows: [], places: [0] };
    b.rows.push(Row { key: 2 });
    both(b);
    viewed(b, "text");
    var o = Outer { count: 0, last: 0, parts: [] };
    enclosed(o, b.rows[0]);
    print(twice(b.count) + key(b) + down(b, 2) + total(b, 0));
}
"""


def refusals(work):
    """Callees whose call can't be replaced by an answer."""
    path = Path(work) / "refused.goose"
    path.write_text(REFUSED)
    # The compiler copies a short function into its caller, so no compiled call is left.
    for caller, callee, message in (("twice", "next", "a function with its own proof has no compiled call"),
                                    ("key", "first", "IR capture: unsupported type"),
                                    ("twice", "missing", "expected exactly one function missing"),
                                    ("down", "down", "recursive call graph")):
        done = command("verify", path, caller, "--auto", "--known", callee, "--wasm", "-O2")
        assert done.returncode and message in done.stderr, f"{caller}: {done.stdout}{done.stderr}"
    cli = load_gooxedo()
    ir = json.loads(cli.checked_ir(cli.compiler()[0], path, 2)[2])
    roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3 and n["right"] >= 0}
    # The callee's own proof takes the record that it changes to be apart from its other arguments.
    for caller, callee in (("both", "put"), ("enclosed", "within"), ("viewed", "spelled")):
        refused(caller, "changes a record that another argument can show",
                lambda: capture_root(ir, roots[caller], known={roots[callee]: False}))
    # Only the caller's proof covers a query that returns a row. But a callee there
    # with its own proof is only assumed, so the caller has to prove its condition.
    seen = [behind_rows(capture_root(ir, roots["total"], known=known).evidence) for known in ({}, {roots["pick"]: False})]
    assert seen == [{roots["at"], roots["pick"]}, {roots["at"]}], seen
    modulecheck.unique_names(ir, ["pick", "at"])
    next(n for n in ir["nodes"] if n["id"] == roots["at"])["token"] = next(n for n in ir["nodes"] if n["id"] == roots["pick"])["token"]
    refused("two functions with one name", "number of functions named pick", lambda: modulecheck.unique_names(ir, ["pick"]))


def uncounted(archive):
    """Without the callee's proof in the archive, a caller doesn't count as proved."""
    index = json.loads(archive.read_text())
    index["functions"] = [f for f in index["functions"] if f["function"] != "weight"]
    shown = io.StringIO()
    with contextlib.redirect_stdout(shown):
        modulecheck.summarize(index)
    assert "Checked 2/" in shown.getvalue() and "2 more use the answers of a function without" in shown.getvalue(), shown.getvalue()


def beside_partial(work):
    """A partial proof can use a function's full proof too, but not the other way round."""
    caller = {"function": "heaviness", "auto": True, "known": ["weight"]}
    callee = {"function": "weight", "auto": True}
    partial = {"partial": True}
    plan = Path(work) / "partial.json"

    def batch(requests, option):
        plan.write_text(json.dumps(requests))
        return command("batch", SOURCE, plan, "--wasm", "-O2", option)

    for requests, option, message in (([caller | partial, callee], "--check-group", "has no statement of when there is an answer"),
                                      ([caller | partial, callee | partial], "--check-known", "uses an incomplete proof"),
                                      ([caller | partial], "--check-known", "has no member proof")):
        done = batch(requests, option)
        assert done.returncode and message in done.stderr, f"{message}: {done.stdout}{done.stderr}"
    done = batch([caller | partial, callee], "--check-known")
    assert done.returncode == 0 and "Compared 1 calls with the called function's own proof." in done.stdout, done.stdout + done.stderr
    archive = Path(next(line for line in done.stdout.splitlines() if line.endswith("module.json")))
    done = command("replay", archive, "--check-known")
    assert done.returncode == 0 and "Compared 1 calls" in done.stdout, done.stdout + done.stderr
    index = json.loads(archive.read_text())
    for kept, message in ((2, "1 more without a statement of when"), (1, "1 more use the answers of a function without")):
        index["functions"] = sorted(index["functions"], key=lambda f: "partial" not in f)[:kept]
        shown = io.StringIO()
        with contextlib.redirect_stdout(shown):
            modulecheck.summarize(index)
        assert message in shown.getvalue(), shown.getvalue()


def check(work):
    planned = json.loads((ROOT / "examples/compiler.json").read_text())
    assert COMPILER == {r["function"] for r in planned if "known" in r}, "list each such function here"
    refusals(work)
    beside_partial(work)
    archive, members = prove()
    with ThreadPoolExecutor(1) as pool:
        replayed = pool.submit(replay, archive)
        found = pairs(members), receipts(members, work)
        replayed.result()
    uncounted(archive)
    print(f"Calls that use the callee's own proof: {len(members)} examples proved and replayed, "
          f"{found[0]} mismatched pairs and {found[1]} forged receipts refused")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(directory)
