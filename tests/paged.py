"""Exercise the compiler's page calculations and both signed slice loads."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel


def wrapper(folder, record):
    assert "forwarding" in record["claims"] and "calls" in record["checks"]
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    statement = nodes[nodes[nodes[root]["right"]]["first"]]
    call = nodes[statement["first"]]
    d, p, key = capture.chain(capture.ReadTable(nodes), call["first"])
    directory, pool = nodes[d["left"]], nodes[p["left"]]
    reject_ir(ir, root, [
        (d, "right", key["id"]), (p, "third", key["id"]),
        (directory, "symbol", pool["symbol"]), (p, "coerced_type", p["type_id"]),
        (ir["types"][d["type_id"]], "flags", 0), (ir["types"][p["type_id"]], "element", 5),
        (nodes[directory["left"]], "type_id", key["type_id"]),
    ])
    # Redirect the callee's only pool read to its other slice. The
    # archived projection may no longer claim a pool element load.
    evidence = json.loads((folder / "capture.json").read_bytes())
    items = {n["id"]: n for n in evidence["nodes"]}
    callee = items[evidence["functions"][1]["root"]]
    first_param = items[callee["first"]]
    second_param = items[first_param["next"]]
    read, = [n for n in items.values() if n["kind"] == 22
             and items[n["left"]]["symbol"] == second_param["symbol"]]
    items[read["left"]]["symbol"] = first_param["symbol"]
    try:
        kernel.projected_fields(evidence, evidence["functions"][0]["projected"])
    except ValueError as exc:
        assert "inconsistent projected record fields" in str(exc), exc
    else:
        raise AssertionError("an unobserved forwarded column was accepted")
    small = record["function"] == "life_par_sr_get"
    first, second = ("41186a", "41306a") if small else ("41e0006a", "41f8006a")
    reject_wasm(folder, record, [
        ("use pool for directory", first, second),
        ("use directory for pool", second, first),
        ("index directory by key", "2004a72007a7", "2004a72006a7"),
    ])


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    capture.replay_rows(folder)
    assert {"lookup", "domain"} <= record["claims"].keys()
    assert {"translation", "preservation", "total", "satisfiable",
            "execution", "compiled", "certified"} <= record["checks"].keys()
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    if record["function"] != "life_paged_get":
        return wrapper(folder, record)
    reject_wasm(folder, record, [
        ("shift by nine", "420a87", "420987"),
        ("clear bit zero", "42ff0783", "42fe0783"),
        ("subtract the slot", "837c2204", "837d2204"),
        ("zero-extend directory", "280200ac2104", "280200ad2104"),
        ("zero-extend payload", "280200ac2103", "280200ad2103"),
        ("read the directory twice", "20012105", "20002105"),
    ])


if __name__ == "__main__":
    check(Path(sys.argv[1]))
