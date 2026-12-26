"""Owners are read through a separate map before calling the dependency writer."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm, tell_apart
from closed_terms import ClosedBook
from proof_terms import wrap
from trusted import capture, kernel


def callers(compiler):
    source = """struct Index { at: i64 }
struct C { ids: const i32[:], dest: i32[:], vec: i32[>..]& }
fn write(c: C&, x: i32) { c.dest[0] = x; c.vec.push(x); }
fn read_write(c: C&, x: i32) { if c.ids[0] == x { return; } c.dest[0] = x; c.vec.push(x); }
fn wrapper(p: Index&, c: C&, i: i64) { if i >= p.at { return; } let id = c.ids[i]; write(c, id); }
fn again(p: Index&, c: C&, i: i64) { if i >= p.at { return; } c.dest[0] = c.ids[i]; write(c, c.ids[i]); }
fn shared(p: Index&, c: C&, i: i64) { if i >= p.at { return; } read_write(c, c.ids[i]); }
"""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "owners.goose"
        path.write_text(source)
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", path]))
    capture.capture_root(ir, capture.select(ir, "wrapper", None, 0)["id"])
    for name in ("again", "shared"):
        root = capture.select(ir, name, None, 0)
        try:
            capture.capture_root(ir, root["id"])
        except ValueError as exc:
            assert "a slice is read beside a table that changes" in str(exc), exc
        else:
            raise AssertionError(f"accepted {name}")


def original(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    assert capture.vector_caller(body.evidence["functions"], nodes)
    owner, = (n for n in nodes.values() if n["kind"] == 21 and ir["tokens"].get(n["token"], {}).get("text") == "owner")
    subtraction, = (n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 22)
    guard, = (n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 38)
    callee = nodes[body.evidence["functions"][1]["root"]]["symbol"]
    call, = (n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == callee)
    reject_ir(ir, root, [(owner, "type_id", 4), (call, "symbol", nodes[root]["symbol"]), (subtraction, "type_id", 4)])
    tell_apart(ir, root, body, [(guard, "integer", 37), (subtraction, "integer", 21)])


def evidence(folder, receipt):
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        path = case / "capture.json"
        saved = json.loads(path.read_bytes())
        root, leaf = saved["functions"]
        call, = root["emission"]["calls"]
        fields = {f["name"]: f["ordinal"] for f in leaf["projected"]["observed"]}
        lent = sorted([*call["fields"], fields["fn_to_idx"]])

        def audit(signature):
            kernel.audit(case, receipt["wasm"], signature, receipt["function"], receipt.get("contracts"))

        audit(receipt["signature"])
        for change in ({"calls": [{**call, "fields": lent}]}, {"revises": [fields["slots"]]}, {"written": 0}):
            changed = copy.deepcopy(saved)
            changed["functions"][0]["emission"].update(change)
            path.write_text(json.dumps(changed))
            # Keep the signature in step with the forgery. The audit
            # must still compare the summary with the evidence of the body.
            effect = changed["functions"][0]["emission"]
            signature = {**receipt["signature"], "emission": effect, "written": effect["written"]}
            try:
                audit(signature)
            except ValueError:
                pass
            else:
                raise AssertionError(f"accepted {change}")
    print("Rejected changes to the written record, slice and call fields")


def comparisons(folder):
    """Compare i32.wrap_i64 and i32.load in either order. The high word must not participate."""
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    book.fuel = 1_000_000

    def w(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    locals_ = w("BaseLocals")
    state = w("Plain", w("Saved"))
    empty = w("EmptyStack")
    offset = w("Offset", 2**64 - 2)
    for n in (2**32 - 2, 2**32 - 1):
        word = w("Full32", n)
        for op in ("Eq32", "Ne32"):
            equal = (n == 2**32 - 2)
            result = w("Flag", wrap(str(equal == (op == "Eq32"))))
            expected = book.quote(w("Run", locals_, w("Push", result, empty), state))
            for a, b in ((word, offset), (offset, word)):
                stack = w("Push", a, w("Push", b, empty))
                value = book.invoke("Wasm_3a_step__with", (w(op), stack, locals_, state, 0, 0))
                assert book.quote(value) == expected, (op, n, book.quote(value), expected)
    print("Compared offsets and full words in both orders")


def check(folder, compiler):
    callers(compiler)
    original(folder)
    receipt = json.loads((folder / "receipt.json").read_bytes())
    # Inlining still leaves a source call, checked against the writer's own entry condition.
    path = Path(__file__).resolve().parents[1] / "examples/step_writers/opt_collect_dep_val.json"
    assert "calls" in receipt["checks"]
    assert json.loads((folder / "contracts.json").read_bytes())[1:] == json.loads(path.read_bytes())
    evidence(folder, receipt)
    comparisons(folder)
    reject_wasm(folder, receipt, [
        ("skip foreign owners", "290300510d00200c", "290300520d00200c"),
        ("read at the map length", "422088590d00", "422088550d00"),
        ("accept negative indices", "20034100480d00", "200341004e0d00"),
        ("shift the encoding", "427f2003ac7da7", "427e2003ac7da7"),
        ("subtract in reverse order", "427f2003ac7da7", "2003ac427f7da7"),
        ("discard fresh dependencies", "470d002005240b", "460d002005240b"),
    ], "BACKEND.ran")
