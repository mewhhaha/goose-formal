"""Mutate checked inputs and independently re-encode type-correct changes to Wasm bodies."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from trusted import capture, wasm
from trusted.layout import Reader


def checked_rows(folder):
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {k: {n["id"]: n for n in rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    root = json.loads((folder / "capture.json").read_bytes())["root"]
    nodes = ir["nodes"]
    original = capture.capture_root(ir, root)
    return ir, root, original


def reject_ir(ir, root, changes):
    for node, key, wrong in changes:
        prior = node[key]
        assert prior != wrong
        node[key] = wrong
        try:
            capture.capture_root(ir, root)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted changed source at {node['id']}.{key}")
        node[key] = prior
    print("Rejected", len(changes), "changes to checked IR")


def reject_wasm(folder, record, cases, goal="Target.execution", callee=None):
    target = record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    selected = target if callee is None else next(c for c in target["callees"] if c["name"] == callee)
    index = selected["function_index"] if callee is not None else None
    start, end = selected["instruction_offset"], selected["end_offset"]
    body = data[start:end]
    arities = dict(target["calls"])
    flags = {g["address"] for g in record["signature"].get("globals", [])}
    # An empty alias list says nothing about string constants. Use the
    # original source evidence to distinguish packed views from powers of two.
    nodes = json.loads((folder / "capture.json").read_bytes())["nodes"]
    views = any(n["kind"] == 14 for n in nodes)

    def quote(raw):
        byte_result = record["signature"]["results"] in ([6], [8])
        images = None
        if views or flags or record["signature"].get("writer") or "streams" in target:
            images = wasm.Static(flags, set(), views, set() if target.get("static_views") else None,
                                 target.get("streams"))
        return wasm.Body.read(Reader(raw), arities.get, [], images, byte_result).declaration(index)

    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Target.bend"
        source = path.read_text()
        original = quote(body)
        assert source.count(original) == 1
        for label, old, new in cases:
            before, after = bytes.fromhex(old), bytes.fromhex(new)
            assert len(before) == len(after) and body.count(before) == 1, label
            altered = body.replace(before, after)
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=data[:start] + altered + data[end:], check=True)
            path.write_text(source.replace(original, quote(altered)))
            run = subprocess.run(["bend", "Verify.bend", "--verdict"], capture_output=True, cwd=case, text=True)
            diagnostic = run.stdout + run.stderr
            if run.returncode == 0 or f"Location: {goal}\n" not in diagnostic:
                raise AssertionError(f"unexpected {label} verdict: {diagnostic[-470:]}")
    print(record["function"], "rejected", len(cases), "type-correct changes during Bend execution")
