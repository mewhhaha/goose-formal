"""Join scalar layout branches and keep branch-local names lexically scoped."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import syntax


def shadow(folder, record):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    local, = (n for n in nodes.values() if n["kind"] == 10 and not n["flags"] & 1)
    target = next(n for n in nodes.values() if n["kind"] == 36 and nodes[n["right"]]["kind"] == 17)
    exit_name, = (nodes[n["first"]] for n in nodes.values() if n["kind"] == 33
                  and nodes[n["first"]]["symbol"] == nodes[target["left"]]["symbol"])
    reject_ir(ir, root, [
        (exit_name, "symbol", local["symbol"]),  # branch-local name escapes
        (nodes[target["left"]], "symbol", local["symbol"]),  # writes an immutable shadow
        (local, "next", -1),  # loses the assignment
        (local, "coerced_type", 4),
    ])
    evidence = json.loads((folder / "capture.json").read_bytes())
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(evidence, rows, sources, record["wasm"])
    # Both names are spelled cached. An in-scope parameter with the same
    # type would pass a slot check but is hidden at this occurrence.
    occurrence = next(n for n in evidence["nodes"] if n["id"] == target["right"])
    occurrence["symbol"] = next(n["symbol"] for n in nodes.values() if n["kind"] == 4 and n["type_id"] == 5)
    try:
        syntax.check_syntax(evidence, rows, sources, record["wasm"])
    except ValueError as exc:
        assert "resolves to a different binding" in str(exc), exc
    else:
        raise AssertionError("accepted the shadowed parameter in place of its local")


def verify():
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/layout_choices"
    result = subprocess.check_output(
        [cli, "batch", source / "choices.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(result.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        folder = module.parent / f"function-{row['root']}"
        record = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
        if record["function"] == "frame_width":
            shadow(folder, record)
            reject_wasm(folder, record, [
                ("cached exit", "20012105", "20042105"),
                ("wrong image width", "42182106", "42202106"),
                ("wrong fallback", "20042106", "20012106"),
                ("lost result", "20062105", "20012105"),
            ], goal="execution")
        else:
            assert record["function"] == "has_region"
            reject_wasm(folder, record, [
                ("wrong nested guard", "200b450d01", "200b450d00"),
                ("reversed post-join test", "4200522105", "4200512105"),
            ], goal="execution")


if __name__ == "__main__":
    verify()
