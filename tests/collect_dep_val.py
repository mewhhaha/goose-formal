"""One fixed slice update beside a push through a referenced vector."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm, tell_apart
from trusted import capture, kernel


def unsupported(compiler):
    source = """struct C { read: const i32[:], extra: i32[:], dest: i32[:], vec: i32[>..]& }
fn alias(c: C&, x: i32) { if c.read[0] == x { return; } c.dest[0] = x; c.vec.push(x); }
fn two(c: C&, x: i32) { if c.extra[0] == x { return; } c.dest[0] = x; c.vec.push(x); }
fn twice(c: C&, x: i32) { c.dest[0] = x; c.vec.push(x); c.vec.push(x); }
"""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "slices.goose"
        path.write_text(source)
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", path]))
    for name in ("alias", "two", "twice"):
        root = capture.select(ir, name, None, 0)
        try:
            capture.capture_root(ir, root["id"])
        except ValueError as exc:
            why = "a slice is read beside a table that changes" if name == "alias" else "unsupported table in a record procedure"
            assert why in str(exc), exc
        else:
            raise AssertionError(f"accepted {name}")


def check(folder, compiler):
    unsupported(compiler)
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    index, = (n for n in nodes.values() if n["kind"] == 22)
    assignment, = (n for n in nodes.values() if n["kind"] == 36 and n["left"] == index["id"])
    step, = (n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 34)
    table = nodes[index["left"]]
    flag, = (n for n in nodes.values() if n["kind"] == 15)
    fields = {f["name"]: f for f in body.projected["observed"]}
    slots = body.projected["fields"][fields["slots"]["ordinal"]]
    reject_ir(ir, root, [(step, "integer", 35), (assignment, "symbol", table["symbol"]),
                         (index, "type_id", 5), (index, "third", index["right"])])
    tell_apart(ir, root, body, [(table, "symbol", slots), (ir["tokens"][flag["token"]], "text", "false")])
    receipt = json.loads((folder / "receipt.json").read_bytes())
    for wrong in ([], [[fields["dep_edges"]["offset"], 1]], [[fields["dep_edges_vec"]["offset"], 2]]):
        target = copy.deepcopy(receipt["wasm"])
        target["procedure"]["rows"] = wrong
        try:
            kernel.audit(folder, target, receipt["signature"], receipt["function"], receipt.get("contracts"))
        except ValueError as exc:
            assert "procedure" in str(exc), exc
        else:
            raise AssertionError(f"accepted reservation {wrong}")
    reject_wasm(folder, receipt, [
        ("skip a changed dependency", "470d000c010b", "460d000c010b"),
        ("test the wrong mode", "4220884200520d00", "4220884200510d00"),
        ("increment the vector length twice", "41016a21044204", "41026a21044204"),
        ("store a different dependency in the vector", "200336020020052007", "200436020020052007"),
        ("ignore the full slice", "422088520d00", "422088510d00"),
        ("forget overflow", "410121032002410110", "410021032002410110"),
        ("write through the length-only slice", "412b6a410810fd17410810fd172903002108", "411b6a410810fd17410810fd172903002108"),
        ("halve the fixed row stride", "2009a74102746a", "2009a74101746a"),
        ("advance the slice count twice", "42017c2108", "42027c2108"),
    ], "BACKEND.ran")
