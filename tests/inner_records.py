"""Prove, run and change functions that read the fields of a record inside another one."""
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import reject_wasm
from trusted import capture, syntax
from tools import manifest

FOLDER = ROOT / "examples/inner_records"
WASM = {
    "inner_sum": [
        ("test the last byte of the number before the flag", "41086a2d0010", "41086a2d000f"),
        ("read the count of the other inner record", "200041086a29030420002903297c", "200041316a29030420002903297c"),
        ("read the count of the inner record twice", "2903042000290329", "290304200029030c"),
        ("subtract the count of the outer record", "2903042000290300", "2903042000290329")],
    "inner_key": [
        ("read the array of the other inner record", "052001200041086a280200", "052001200041316a280200"),
        ("read the second number of a row", "41116c6a29030021", "41116c6a29030821"),
        ("answer zero for a missing row", "427f21020c01", "420021020c01")],
    "inner_note": [
        ("add the row to the other inner record", "200041086a2802002102", "200041316a2802002102"),
        ("add a row that names the first one", "427f210a", "4200210a"),
        ("store the place as the count", "2002200837031120", "2002200837030420"),
        ("store the count as the first number", "200220083703290b0b", "200220083703210b0b")],
    "inner_place": [
        ("store the number behind the row", "2002370300200520023703082004", "2002370300200520023703102004"),
        ("copy half of the row", "200420054110fc0a0000", "200420054108fc0a0000")],
    "inner_mark": [
        ("store one as the second number", "2005420037030820", "2005420137030820"),
        ("copy half of the row", "200420054110fc0a0000", "200420054108fc0a0000")],
}
REFUSED = """
struct Leaf { count: i64, last: i64 }
struct Part { leaf: Leaf, count: i64, room: Leaf }
struct Outer { total: i64, part: Part, leaf: Leaf, other: Leaf }
root struct Holder { total: i64, leaf: Leaf, rows: Leaf[>..] }
fn fine(o: Outer&, i: i64) { if i > o.leaf.count { o.leaf.last = i; } o.total = o.other.last; }
fn chain(o: Outer&, i: i64) { if i > o.part.leaf.count { o.part.leaf.last = i; } }
fn whole(o: Outer&, i: i64) { if i > o.leaf.count { o.leaf = o.other; } }
fn lend(l: Leaf&) { l.last = l.count; }
recursive fn lent(o: Outer&, i: i64) { if i > o.leaf.count { lend(o.leaf); lent(o, i - 1); } }
fn holder(o: Holder&, i: i64) { if i > o.leaf.count { o.leaf.last = i; } }
"""
ACCEPTED = {"fine"}


def saved(folder):
    """The checked rows of a proof as its replay reads them, with the captured root and the sources."""
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {key: {n["id"]: n for n in rows[key]} for key in capture.TABLES}
    ir |= {key: rows[key] for key in ("pointer_bytes", "inner")}
    data = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    return ir, json.loads((folder / "capture.json").read_bytes())["root"], data


def forged(folder):
    """No other field, place or name of a field passes both the capture and the check of the source."""
    ir, root, data = saved(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    fields = {n["id"]: n for n in nodes.values() if n["kind"] == 6}
    uses = [n for n in nodes.values() if n["kind"] == 21]
    inner = [n for n in uses if "outer" in tokens[n["token"]]]
    assert inner

    def read(tables):
        captured = capture.capture_root(tables, root)
        syntax.check_syntax(captured.evidence, captured.checked_rows, data)
        return captured

    original = read(ir)
    assert original.reading.startswith("%")
    text = lambda n: tokens[n["token"]]["text"]
    changes = []
    for n in uses:
        # Another field of the same type, by its number alone and with its name.
        for other in fields.values():
            if other["type_id"] == n["type_id"] and other["id"] != n["symbol"]:
                changes.append((f"{text(other)} for {text(n)}", [("nodes", n["id"], {"symbol": other["id"]})]))
                name = text(other)
                changes.append((f"{name} for {text(n)} with its name", [
                    ("nodes", n["id"], {"symbol": other["id"]}), ("tokens", n["token"], {"text": name})]))
                if "outer" in tokens[n["token"]] and "." in name:
                    outer = tokens[n["token"]]["outer"] | {"text": name.split(".")[0]}
                    changes.append((f"{name} for {text(n)} with both names", [
                        ("nodes", n["id"], {"symbol": other["id"]}), ("tokens", n["token"], {"text": name, "outer": outer})]))
    for n in inner:
        token = tokens[n["token"]]
        for key, wrong in {"line": token["line"] + 1, "column": token["outer"]["column"] + 1, "text": "tale", "source": 99}.items():
            changes.append((f"another {key} of the outer name", [("tokens", token["id"], {"outer": token["outer"] | {key: wrong}})]))
        changes.append(("no outer name", [("tokens", token["id"], {"outer": None})]))
    for field in fields.values():
        for by in (-1, 1, 8):
            changes.append((f"{text(field)} at another place", [("nodes", field["id"], {"integer": field["integer"] + by})]))
        if field["next"] in fields:
            changes.append((f"{text(field)} without the field behind it", [("nodes", field["id"], {"next": fields[field["next"]]["next"]})]))
    for label, edits in changes:
        tables = copy.deepcopy(ir)
        for table, i, values in edits:
            tables[table][i].update(values)
            if values.get("outer", True) is None:
                del tables[table][i]["outer"]
        try:
            read(tables)
        except (KeyError, ValueError):
            continue
        raise AssertionError(f"accepted {label}")
    # The mark tells the extractor how to read the function, so the saved rows have to keep it.
    assert capture.capture_root({k: v for k, v in ir.items() if k != "inner"}, root).reading != original.reading
    print("Rejected", len(changes), "changes to fields of inner records")


def refused(work, compiler):
    """Both readers refuse the same functions."""
    path = work / "inner_refused.goose"
    path.write_text(REFUSED)
    ir = json.loads(subprocess.check_output([compiler, "--library", "--check", "--dump-ir", path]))
    ir |= {key: {n["id"]: n for n in ir[key]} for key in capture.TABLES}
    words = {i: t["text"] for i, t in ir["tokens"].items()}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"].values() if n["kind"] == 3}
    for name, root in roots.items():
        second = subprocess.run([ROOT / "gooxedo", "model", "--library", path, name], capture_output=True)
        try:
            capture.read_root(ir, root)
            error = None
        except ValueError as refusal:
            error = refusal
        assert (error is None) == (second.returncode == 0), (name, error, second.stderr)
        if error is not None:
            # The coverage report gives the reason of the plain reading.
            reason, _ = manifest.diagnose(ir, root, {0: path.read_bytes()})
            assert reason and reason in str(error), (name, reason, error)
        if name != "lend":
            assert (error is None) == (name in ACCEPTED), (name, error)
    print("Refused", len(roots) - len(ACCEPTED) - 1, "uses of inner records")


def verify():
    output = "".join(subprocess.check_output(
        [ROOT / "gooxedo", "batch", FOLDER / program, FOLDER / plan, "--wasm", "-O2"], text=True)
        for program, plan in (("inner.goose", "plan.json"), ("place.goose", "place.json")))
    receipts = [Path(line) for line in output.splitlines() if line.endswith("receipt.json")]
    assert len(receipts) == len(WASM)
    for path in receipts:
        folder = path.parent
        subprocess.run([ROOT / "gooxedo", "replay", path, "--require-current"], check=True)
        receipt = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        forged(folder)
        # The function that writes is run one statement at a time.
        reject_wasm(folder, receipt, WASM[receipt["function"]], "ran" if "emission" in receipt["signature"] else "Target.execution")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temporary:
        refused(Path(temporary), os.environ["GOOSEW"])
    verify()
