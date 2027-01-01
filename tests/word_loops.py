"""Bounds and controls for the optimizer's scalar word loops."""
import json
from math import isqrt
import sys
from pathlib import Path
import subprocess
import tempfile

from changes import checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from step_entries import outcome
from tools import extractor
from trusted import capture, kernel, syntax


def readers(goosew):
    # The fuel does not depend on either input. The first parameter is
    # only a delay, even when it is signed and the carry is unsigned.
    program = """
fn main() {}
fn carry(a: u64, b: u64) -> u64 {
    var x = a;
    var y = b;
    while y != 0 {
        let c = (x & y) << 1;
        x = x ^ y;
        y = c;
    }
    return x;
}
fn mix(a: i64, b: u64) -> u64 {
    var y = b;
    while y != 0 { y = y >> 1; }
    return y;
}
fn unchanged(a: u64, b: u64) -> u64 {
    var x = a;
    while b != 0 { x = x >> 1; }
    return x;
}
fn narrow(a: u32) -> u32 {
    var x = a;
    while x != 0 { x = x >> 1; }
    return x;
}
fn no_input() -> u64 {
    var x: u64 = 12;
    while x != 0 { x = x >> 1; }
    return x;
}
"""
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "loops.goose"
        source.write_text(program)
        raw = subprocess.check_output([goosew, "--no-daemon", "--library", "-O2", "--check", "--dump-ir", source])
    ir = json.loads(raw)
    lookup = capture.Selector(ir)
    for name in ("carry", "mix", "unchanged", "narrow", "no_input"):
        root = lookup.select(name)["id"]
        result = subprocess.run([*extractor.command(len(raw)), name, "+" + str(root)], input=raw,
                                capture_output=True)
        allowed = name in ("carry", "mix")
        assert result.returncode == (0 if allowed else 1), (name, result.stderr)
        try:
            cap = capture.capture_root(ir, root, general=True)
        except ValueError as exc:
            assert not allowed, (name, exc)
        else:
            assert allowed, name
            assert b"S.allowed(63n, v0)" in result.stdout
            assert "G.Limited{63n, 1n," in cap.modules()["Capture.bend"]
    print("Both readers accepted two changing word loops and rejected three unsupported forms")


def source(folder):
    ir, root, original = checked_rows(folder)
    entry, = original.evidence["functions"]
    assert entry["loops"] == [{"limit": ["sum", ["literal", 64], ["literal", 1]], "loops": []}]
    assert original.reading == "+"
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    test = nodes[loop["left"]]
    temp, update, carry = kernel.siblings(nodes[loop["right"]]["first"], nodes)
    step = nodes[temp["right"]]
    mask, shift = nodes[step["left"]], nodes[step["right"]]
    result = nodes[nodes[loop["next"]]["first"]]
    first = nodes[root]["first"]
    left, right = nodes[first]["symbol"], nodes[nodes[first]["next"]]["symbol"]

    # A test on either unmodified parameter cannot justify the fuel rule.
    invalid = [
        (nodes[test["left"]], "symbol", left), (nodes[test["left"]], "symbol", right),
        (test, "type_id", 9), (step, "type_id", 1), (mask, "type_id", 1),
        (nodes[carry["right"]], "type_id", 1), (result, "type_id", 1),
        (nodes[update["left"]], "symbol", -1), (nodes[carry["left"]], "symbol", -1),
    ]
    for node, field, wrong in invalid:
        prior = node[field]
        assert prior != wrong
        node[field] = wrong
        try:
            capture.capture_root(ir, root, general=True)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted altered IR at {node['id']}.{field}")
        finally:
            node[field] = prior

    # These are other readable programs. The old source is not evidence for them.
    files = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(original.evidence, original.checked_rows, files)
    alternatives = [
        (shift, "integer", 2),
        (nodes[test["right"]], "integer", 1),
        (result, "symbol", nodes[test["left"]]["symbol"]),
    ]
    for node, field, wrong in alternatives:
        prior = node[field]
        assert prior != wrong
        token = ir["tokens"][node["token"]]
        text = token["text"]
        if field == "integer":
            token["text"] = str(wrong)
        node[field] = wrong
        try:
            changed = capture.capture_root(ir, root, general=True)
            assert changed.modules()["Capture.bend"] != original.modules()["Capture.bend"]
            try:
                syntax.check_syntax(changed.evidence, changed.checked_rows, files)
            except ValueError as exc:
                expected = "differs from source" if field == "integer" else "resolves to a different binding"
                assert expected in str(exc), exc
            else:
                raise AssertionError("a different carry loop reused the original source")
        finally:
            node[field] = prior
            token["text"] = text
    print("Rejected", len(invalid), "invalid loop edits and", len(alternatives), "stale source files")
    return entry


def square_root(folder, record):
    from types import SimpleNamespace
    import proof_loops
    ir, root, original = checked_rows(folder)
    entry, = original.evidence["functions"]
    source_text = (folder / "PROOF.bend").read_text()
    assert proof_loops.requests_agreement(original, source_text)
    assert not proof_loops.requests_agreement(original, source_text.replace("import ./LoopAgreement", "# import ./LoopAgreement"))
    # The word scan recognizer also sees incomplete evidence from other loops.
    for evidence in ({"functions": [{"loops": [{}]}]},
                     {"functions": [entry], "known": [[1, True, 0]]},
                     {"functions": [entry, entry]}):
        assert not proof_loops.requests_agreement(SimpleNamespace(evidence=evidence), source_text)
    assert "rounded" in record["claims"] and "LoopAgreement.bend" in record["artifacts_sha256"]
    reject_body_uses(folder, 12)
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == 12
    reject_ir(ir, root, edits, general=True)
    return entry


def roots(proof):
    book = ClosedBook(proof, budget=3)
    fuel, nodes = book.fuel, book.nodes
    mask = (1 << 64) - 1
    inputs = [-(1 << 63), -7, -1, 0, (1 << 63) - 1]
    inputs += [n * n + delta for n in (1, 2, 3, 511, 512, 513, 1024, 1025) for delta in (-1, 0, 1)]
    for upper in inputs:
        args = (upper & mask,)
        root = min(1025, isqrt(max(0, upper - 1)))
        want = book.quote(wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", root)))
        book.fuel, book.nodes = fuel, nodes
        assert outcome(book, args, "Capture_3a_tree") == want, upper
        book.fuel, book.nodes = fuel, nodes
        assert book.quote(book.invoke("Model_3a_run", args)) == want, upper
    print("Checked", len(inputs), "signed square-root cases in the source and model")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["general"] and "total" in record["checks"] and "partial" not in record
    square = record["function"] == "opt_isqrt_lt"
    entry = square_root(folder, record) if square else source(folder)
    proof = (folder / "Proof.bendtt").read_text()

    def audit(fn):
        kernel.exact_checks(proof, record["signature"], record["wasm"], None, None,
                            limits=capture.query_loops([fn]))

    audit(entry)
    for count in (63, 65):
        changed = {"limit": ["sum", ["literal", count], ["literal", 1]], "loops": []}
        try:
            audit({**entry, "loops": [changed]})
        except ValueError as exc:
            assert "unexpected Target_3a_execution statement" in str(exc), exc
        else:
            raise AssertionError("an altered round limit reused a word-loop proof")
    if square:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 20000))
            roots(proof)
        finally:
            sys.setrecursionlimit(limit)
        reject_wasm(folder, record, [
            ("start above zero", "42002102", "42012102"),
            ("smaller initial limit", "4281082103", "4280082103"),
            ("exit before equality", "20022003590d01", "20022003550d01"),
            ("round the midpoint down", "7c42017c420187", "7c42007c420187"),
            ("halve twice", "4201872104", "4202872104"),
            ("add instead of squaring", "200420047e", "200420047c"),
            ("include exact squares", "7e2000590d00", "7e2000550d00"),
            ("move the wrong endpoint", "200421020c01", "200421030c01"),
            ("keep the middle in the lower half", "42017d2103", "42007d2103"),
            ("return last middle", "200221010c00", "200421010c00"),
        ], "BACKEND.runs")
        return
    reject_wasm(folder, record, [
        ("start with the wrong carry", "20012104", "20002104"),
        ("inverted exit", "4200510d01", "4200520d01"),
        ("use union for carry", "2004834201", "2004844201"),
        ("shift carry twice", "4201862105", "4202862105"),
        ("forget an exclusive bit", "2004852103", "2004832103"),
        ("return the carry", "200321020c", "200421020c"),
    ], "BACKEND.entered")
