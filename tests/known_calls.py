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
PARTIAL = ROOT / "examples/known/partial.goose"
# tests/wasm_functions.py runs these callers with the callees' real code.
ENGINE = {"cg_fill_each", "type_linear_tracked", "type_linear_emptyable", "type_linear_pointee"}
# These callers have full-memory checks in step_writers, record_writers
# numbered_output or loop_functions, including lookups with missing and direct entries.
COMPILER = ENGINE | {"cg_resolve_pointer", "cg_vector_memory", "opt_collect_name",
                     "cc_run_skip", "cc_run_writer", "cc_image_padding", "cg_emit_in_span",
                     "cc_indirect", "cc_helper_indirect", "cc_transfer_width", "cc_map_value", "opt_kill_mutable_arrays",
                     "cg_index_simple_local", "cg_hoist_find",
                     "cg_inline_argument", "cg_callback_expression", "cg_named_result", "cc_has_capture",
                     "cc_inline_argument", "thread_queue_declaration", "cc_queue_declaration", "ws_fn_is_eligible",
                     "operation_return", "operation_reject_if", "operation_variant_arm",
                     "cg_image_owner", "cg_region_value", "life_root_relation", "life_tf_holds", "node_layout_aux",
                     "cc_emit_simple_while_leaf", "cc_tuple_channels", "cc_stage_leave", "cc_channel_target",
                     "cc_flat_relative_image", "cc_bounded_relative_image", "cc_flat_image_reference",
                     "check_find_member",
                     "check_set_assigned", "check_set_narrowed", "lin_set", "check_names_storage",
                     "cg_record_prefix", "cg_byte_record_bound", "cg_sroa_has_padding",
                     "cg_index_add_scaled", "cg_publish_header", "cg_sp_resolve_params",
                     "cg_resolve_location", "cg_temporary", "cg_wire_add_i64",
                     "wB_slice_repoint", "cg_sp_call_fix", "cg_message_bytes",
                     "cg_frame_tail_destination", "cg_region_cursor_slot", "cg_region_publish_at", "cg_owner_read_capacity",
                     "cg_set_array_anchor", "cc_export_c_type", "cc_param", "parse_deprecated", "cg_copy_frame_prefix"}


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
    assert modulecheck.match_known(proofs) == 4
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
        "free space in every round": (differs, lambda p: code(p)["callees"].append({"known": {"restocked": True}})),
        "unreported work list": (differs, lambda p: code(p)["callees"].append({"known": {"work_list": True}})),
        "unneeded work list": (differs, put(needs, "work_list", True)),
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
    receipt, _ = load(folder)
    proof = (folder / "Proof.bendtt").read_text()
    index = next(c["function_index"] for c in receipt["wasm"]["callees"] if "known" in c)
    body = re.search(rf"^Target_3a_callee{index} : Wasm_3a_Code =\n(  .*)$", proof, re.M)[1]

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
        "answers of another function": dict(source=("512n}", "513n}")),
        "an empty body": dict(proof=(body, "  (.Wasm_3a_End, ())")),
        "a fixed list of answers": dict(proof=("(.Wasm_3a_AnswersAt, ", "(.Wasm_3a_SetAt, ")),
    }

    return forge(folder, changes, work)


def forge(folder, changes, work):
    """Make each of these changes in a copy of a finished proof. All but "nothing" have to be refused."""
    receipt, capture = load(folder)
    proof, source = (folder / "Proof.bendtt").read_text(), (folder / "Capture.bend").read_text()
    keep = lambda *_: None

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
            check = lambda: kernel.audit(case, wasm, receipt["signature"], receipt["function"], receipt.get("contracts"), receipt.get("returns"),
                                         pin=True, partial=receipt.get("partial", False))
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


def writers(caller, callee, work):
    """Forge the proof of a function that hands its byte buffer to a writer with its own proof.

    Both folders are finished proofs: cc_run_skip prints a number with cc_number.
    """
    proofs = {load(folder)[1]["root"]: load(folder) for folder in (caller, callee)}
    (outer, inner), differs = proofs, "differs from its proof in"
    assert modulecheck.match_known(proofs) == 1
    assert "partial" not in proofs[outer][0] and "partial" not in proofs[inner][0]
    # The full caller needs a full proof of cc_number. Also check the
    # weaker pairing rule separately, using copies of both receipts.
    partial = copy.deepcopy(proofs)
    partial[outer][0].pop("contracts")
    partial[outer][0]["partial"] = True
    partial[inner][0]["partial"] = True
    assert modulecheck.match_known(partial) == 1

    entry = lambda p: next(f for f in p[outer][1]["functions"] if "known" in f)
    needs = lambda p: next(c for c in p[outer][0]["wasm"]["callees"] if "known" in c)["known"]
    pairs = {
        "less room": (differs, lambda p: needs(p).update(room=needs(p)["room"] - 1)),
        "less stack": (differs, lambda p: needs(p).update(stack=0)),
        "a lent row": (differs, lambda p: needs(p).update(rows=[1])),
        "another buffer": (differs, lambda p: entry(p)["writer"].update(id=5)),
        "no buffer": (differs, lambda p: entry(p).pop("writer")),
        "a buffer in a record": (differs, lambda p: p[inner][1]["functions"][0]["writer"].update(position=1)),
        "a written module variable": (differs, lambda p: p[inner][1].update(output_globals=[])),
        "another number": (differs, lambda p: entry(p).update(params=[entry(p)["params"][0], 4])),
        "a module setting": (differs, lambda p: entry(p)["known"].update(flags=[3])),
        "room by a length": ("assumes more than a call can state", lambda p: p[inner][0]["wasm"].update(spare_lengths=[0])),
        "partial proof for a full caller": ("incomplete proof", lambda p: p[inner][0].update(partial=True)),
    }
    partial_pairs = {
        "hidden error report": ("hides an error report", lambda p: p[inner][0].update(assumes=["diagnose"])),
    }
    for original, edits in ((proofs, pairs), (partial, partial_pairs)):
        for name, (message, change) in edits.items():
            forged = copy.deepcopy(original)
            change(forged)
            refused(name, message, lambda: modulecheck.match_known(forged))

    def target(change):
        return dict(target=lambda w: change(next(c for c in w["callees"] if "known" in c)["known"]))

    def stated(change):
        return dict(capture=lambda c: change(next(f for f in c["functions"] if "known" in f)))

    given = "G.Known{G.Filled{8n, G.Whole{9n, G.Complete{}}}, S.Octets{}, 512n}"
    changes = {
        "nothing": {},
        "less room": target(lambda n: n.update(room=0)),
        "more room": target(lambda n: n.update(room=n["room"] + 1)),
        "no stack": target(lambda n: n.update(stack=0)),
        "a free row": target(lambda n: n.update(rows=[1])),
        "a field": target(lambda n: n.update(keys=[0], offsets=[0])),
        "another form of the answer": stated(lambda f: f["known"].update(shape="S.Numeral{}")),
        "an answer beside the buffer": stated(lambda f: f.update(results=[5])),
        "a buffer in another place": stated(lambda f: f.update(params=f["params"][::-1])),
        "a changed field": stated(lambda f: f["known"].update(written=0, changes=[0])),
        "a module setting": stated(lambda f: f["known"].update(flags=[3])),
        "another buffer": stated(lambda f: f["writer"].update(id=5)),
        "a frame of its own": stated(lambda f: f["writer"].update(scratch_blocks=[1])),
        "no writer": stated(lambda f: f.pop("writer")),
        "the buffer as a plain value": dict(source=("G.Filled{8n, ", "G.Whole{8n, ")),
        "the number as a buffer": dict(source=("G.Whole{9n, ", "G.Filled{9n, ")),
        "a number as the answer": dict(source=("S.Octets{}", "S.Numeral{}")),
        "no number": dict(source=(given, given.replace("G.Whole{9n, G.Complete{}}", "G.Complete{}"))),
    }
    receipts = forge(caller, changes, work)
    print(f"Calls of a writer with its own proof: {len(pairs) + len(partial_pairs)} mismatched pairs "
          f"and {receipts} forged receipts refused")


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


def projections(archive, members):
    """A parallel survey without callee proofs cannot decide a caller's projection."""
    from tools import manifest

    index = json.loads(archive.read_bytes())
    ir = json.loads((archive.parent / "Checked.json").read_bytes())
    roots = {name: key for name, (_, key) in members.items()}
    callers = {roots[item["function"]] for item in json.loads(PLAN.read_bytes()) if "known" in item}
    # Give every caller a first failure in the preliminary survey. A
    # separate failure outside these callers must remain in all counts.
    found = dict.fromkeys(modulecheck.declarations(ir), (None, None))
    for key in callers:
        found[key] = "would expand the callee", roots["weight"]
    other = roots["mark"]
    found[other] = "different failure", other
    report = manifest.summarize(archive.parent, index, None, None, found)
    assert report["first_failure"] == {"different failure": 1}
    assert report["blocked_declarations"] == {other: [other]}
    assert report["totals"]["projected"] == len(found) - 1
    for row in report["functions"]:
        if row["root"] in callers:
            assert row["failure"] is row["blocker"] is None
    # Still check the current syntax and require every named proof.
    known = {roots["weight"]: False}
    sources = {i: Path(name).read_bytes() for i, name in enumerate(ir["sources"])}
    root = roots["heavier"]
    failure, at = manifest.diagnose(ir, root, dict.fromkeys(sources, b""), known)
    assert failure.startswith("source check:") and at == root, (failure, at)
    assert manifest.diagnose(ir, root, sources, {**known, other: False}) == (
        "projection uses different callee proofs", root)


def uncounted(archive):
    """Without the callee's proof in the archive, a caller doesn't count as proved."""
    index = json.loads(archive.read_text())
    index["functions"] = [f for f in index["functions"] if f["function"] != "weight"]
    shown = io.StringIO()
    with contextlib.redirect_stdout(shown):
        modulecheck.summarize(index)
    assert "Checked 4/" in shown.getvalue() and "2 more use the answers of a function without" in shown.getvalue(), shown.getvalue()


def beside_partial(work):
    """A partial proof can use a function's full proof, but not the other way round."""
    caller = {"function": "heaviness", "auto": True, "known": ["weight"]}
    callee = {"function": "weight", "auto": True}
    partial = {"partial": True}
    plan = Path(work) / "partial.json"

    def batch(requests, option):
        plan.write_text(json.dumps(requests))
        return command("batch", SOURCE, plan, "--wasm", "-O2", option)

    for requests, option, message in (([caller | partial, callee], "--check-group", "has no statement of when there is an answer"),
                                      ([caller | {"contracts": str(PLAN.parent / "heaviness.json")}, callee | partial], "--check-known", "uses an incomplete proof"),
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


def partials():
    """Partial proofs that use other partial proofs, also two deep and behind an error report."""
    done = command("batch", PARTIAL, PARTIAL.with_name("partial-plan.json"), "--wasm", "-O2", "--check-known")
    assert done.returncode == 0 and "Compared 3 calls with the called function's own proof." in done.stdout, done.stdout + done.stderr
    assert "0/" in done.stdout and "3 more without a statement of when" in done.stdout and "2 more only for inputs" in done.stdout, done.stdout
    archive = Path(next(line for line in done.stdout.splitlines() if line.endswith("module.json")))
    folders = {f["function"]: (archive.parent / f"function-{f['root']}", f["root"]) for f in json.loads(archive.read_text())["functions"]}
    proofs = {root: load(folder) for folder, root in folders.values()}
    assert modulecheck.match_known(proofs) == 3
    roots = {name: root for name, (_, root) in folders.items()}
    receipt = lambda p, name: p[roots[name]][0]
    # `stamp_four` calls only `stamp_both`. The proof of that one uses `stamp`.
    evidence = proofs[roots["stamp_four"]][1]
    assert [r for r, *_ in evidence["known"]] == [roots["stamp_both"]], evidence["known"]
    assert [r for r, _ in evidence["order"]] == [roots["stamp"], roots["stamp_both"]], evidence["order"]
    assert receipt(proofs, "claim_both")["assumes"] == ["diagnose"]
    for name, (message, change) in {
        "no proof two calls below": ("has no member proof", lambda p: p.pop(roots["stamp"])),
        "a full caller": ("incomplete proof", lambda p: receipt(p, "stamp_both").pop("partial")),
        "a callee that assumes a call": ("incomplete proof", lambda p: (receipt(p, "stamp").pop("partial"), receipt(p, "stamp").update(assumes=["x"]))),
        "a hidden report": ("hides an error report", lambda p: receipt(p, "claim_both").pop("assumes")),
        "another report": ("hides an error report", lambda p: receipt(p, "claim_both").update(assumes=["fail"])),
        "a new report below": ("hides an error report", lambda p: receipt(p, "stamp").update(assumes=["diagnose"])),
        "a cycle": ("rests on itself", lambda p: p[roots["stamp"]][1]["functions"].append({"root": roots["stamp_both"]})),
    }.items():
        changed = copy.deepcopy(proofs)
        change(changed)
        refused(name, message, lambda: modulecheck.match_known(changed))
    # The capture has to name the report too, although only the called function meets it.
    folder, root = folders["claim_both"]
    text, evidence = (folder / "Capture.bend").read_text(), proofs[root][1]
    assert "G.Abort{}" not in text and evidence["stops"] == ["diagnose"], evidence["stops"]
    kernel.audit_stops(evidence, text, True)
    refused("a report without a call", "invalid list of error reports",
            lambda: kernel.audit_stops({k: v for k, v in evidence.items() if k != "known"}, text, True))
    done = command("replay", archive, "--check-known")
    assert done.returncode == 0 and "Compared 3 calls" in done.stdout, done.stdout + done.stderr
    for name, (folder, _) in folders.items():
        subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    index = json.loads(archive.read_text())
    index["functions"] = [f for f in index["functions"] if f["function"] != "stamp"]
    shown = io.StringIO()
    with contextlib.redirect_stdout(shown):
        modulecheck.summarize(index)
    assert "2 more use the answers of a function without" in shown.getvalue(), shown.getvalue()
    print("Three partial proofs use other partial proofs, and seven forged pairs were refused")


def check(work):
    planned = json.loads((ROOT / "examples/compiler.json").read_text())
    assert COMPILER == {r["function"] for r in planned if "known" in r}, "list each such function here"
    refusals(work)
    beside_partial(work)
    partials()
    archive, members = prove()
    projections(archive, members)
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
