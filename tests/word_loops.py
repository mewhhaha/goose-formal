"""Bounds and controls for the optimizer's scalar carry loop."""
import json
from pathlib import Path
import subprocess
import tempfile

from changes import checked_rows, reject_wasm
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


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["general"] and "total" in record["checks"] and "partial" not in record
    entry = source(folder)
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
            raise AssertionError("an altered round limit reused a carry proof")
    reject_wasm(folder, record, [
        ("start with the wrong carry", "20012104", "20002104"),
        ("inverted exit", "4200510d01", "4200520d01"),
        ("use union for carry", "2004834201", "2004844201"),
        ("shift carry twice", "4201862105", "4202862105"),
        ("forget an exclusive bit", "2004852103", "2004832103"),
        ("return the carry", "200321020c", "200421020c"),
    ], "BACKEND.entered")
