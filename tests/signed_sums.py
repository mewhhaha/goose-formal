"""Check the width and operation of signed sums and differences."""
import json
import subprocess

from changes import checked_rows, reject_ir, reject_wasm, shaped_model
from trusted import capture


def result_width(goosew, work):
    """Widening the result of i32 arithmetic leaves its overflow check at i32."""
    source = work / "widened.goose"
    for op in ("+", "-"):
        source.write_text(f"fn wide(a: i32, b: i32) -> i64 {{ return a {op} b; }}\n")
        raw = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source])
        ir = json.loads(raw)
        root, = [n["id"] for n in ir["nodes"] if n["kind"] == 3]
        binary, = [n for n in ir["nodes"] if n["kind"] == 19]
        tree = capture.capture_root(ir, root).modules()["Capture.bend"]
        model = shaped_model(raw, "wide", root)
        assert "G.Widen32{G.Compute32{" in tree
        assert model.returncode == 0 and b"S.widen32(S.calculate_at(31n," in model.stdout, model

        # Changing both width fields would instead sign extend each operand first.
        assert binary["type_id"] == binary["aux"] == 4
        binary["type_id"] = binary["aux"] = 5
        try:
            capture.capture_root(ir, root)
        except ValueError as exc:
            assert "expected an i64 operand" in str(exc), exc
        else:
            raise AssertionError("promoted two i32 operands to i64")
        model = shaped_model(json.dumps(ir).encode(), "wide", root)
        assert model.returncode and b"unsupported binary operator or operand types" in model.stderr, model


def check(folder):
    ir, root, _ = checked_rows(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    binary, = [n for n in ir["nodes"].values() if n["kind"] == 19]
    token = ir["tokens"][binary["token"]]
    add = name.startswith("add")
    other = 22 if add else 21
    reject_ir(ir, root, [(binary, "integer", other), (token, "kind", other),
                         (token, "text", "-" if add else "+"), (binary, "aux", 1),
                         (ir["nodes"][binary["left"]], "type_id", 1),
                         (ir["nodes"][binary["right"]], "type_id", 1)])
    # The two codes can agree with each other and still disagree with the spelling.
    token["kind"] = other
    reject_ir(ir, root, [(binary, "integer", other)])

    if name in ("add", "subtract"):
        return
    plus, minus = ("6a", "6b") if name.endswith("_i32") else ("7c", "7d")
    edits = [("subtract", plus, minus) if add else ("add", minus, plus)]
    if "_narrow_" in name:
        edits.append(("zero extend the signed word", "ac", "ad"))
    reject_wasm(folder, record, edits)
