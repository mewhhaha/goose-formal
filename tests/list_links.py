"""Test the two list-link profiles against real compiler code and deliberate changes."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture
from trusted.modulecheck import member
from changes import checked_rows, reject_ir, reject_wasm


CASES = {
    "parse_link": [
        ("skip the zero node", "20034200590d00", "20034200550d00"),
        ("test last instead of first", "2001410810fd17290300", "2002410810fd17290300"),
        ("wrong endpoint on first insertion", "2001210420032106", "2002210420032106"),
        ("different stride", "4106746a", "4105746a"),
        ("different next column", "41206a410410", "41246a410410"),
        ("update first instead of last", "2002210420032106", "2001210420032106"),
    ],
    "check_list_push": [
        ("wrong sentinel", "427f210b", "4200210b"),
        ("partial row copy", "4110fc0a0000", "410ffc0a0000"),
        ("use first as index", "41086a410810fd17410810fd17290300220c", "41006a410810fd17410810fd17290300220c"),
        ("different stride", "4104746a", "4105746a"),
        ("wrong linked index", "200a210b2004410810fd17200b3703000b", "2002210b2004410810fd17200b3703000b"),
        ("skip count increment", "42017c210a", "42007c210a"),
    ],
}


def check_source(folder):
    ir, root, source = checked_rows(folder)
    nodes = ir["nodes"]
    statements = list(capture.chain(capture.ReadTable(nodes), nodes[nodes[root]["right"]]["first"]))
    branch = next(n for n in statements if n["kind"] == 27 and n["third"] >= 0)
    head = nodes[nodes[branch["right"]]["first"]]
    link = nodes[nodes[branch["third"]]["first"]]
    dest = nodes[link["left"]]
    index = nodes[dest["left"]]
    tail = nodes[branch["next"]]
    mutations = [(branch, "third", branch["right"]), (head, "next", link["id"]),
                 (tail, "left", head["left"]), (index, "right", tail["right"]),
                 (dest, "symbol", source.tables[0]["fields"][0])]
    if source.link == "cells":
        early = statements[0]
        cell = ir["types"][source.evidence["functions"][0]["params"][1]]
        cast = nodes[link["right"]]
        mutations += [(cell, "flags", 4), (early, "third", early["right"]),
                      (cast, "flags", cast["flags"] | 512), (early, "left", branch["left"])]
    else:
        inc = statements[-1]
        item = nodes[nodes[statements[1]["first"]]["next"]]
        default = nodes[nodes[item["first"]]["next"]]
        mutations += [(tail, "next", -1), (nodes[inc["right"]], "integer", 2),
                      (default, "right", nodes[item["first"]]["right"]), (link, "right", inc["right"])]
    reject_ir(ir, root, mutations)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "preservation", "total", "satisfiable", "execution",
            "compiled", "certified"} <= record["checks"].keys()
    capture.replay_rows(folder)
    check_source(folder)
    subprocess.run(["node", ROOT / "tests/list_links.mjs", folder], check=True)
    if record["wasm"]["optimization"] == 2:
        reject_wasm(folder, record, CASES[record["function"]])


def fixture(work):
    examples = ROOT / "examples/links"
    source = examples / "list.goose"
    result = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source, examples / "plan.json", "--complete", "--check-calls", "--wasm", "-O2"],
        text=True)
    module = Path(result.splitlines()[-1])
    functions = json.loads(module.read_bytes())["functions"]
    assert {e["function"] for e in functions} == {*CASES, "grow_indices"}
    for fn in functions:
        if fn["function"] in CASES:
            folder = member(module.parent, fn["root"]).parent
            subprocess.run(["node", ROOT / "tests/list_links.mjs", folder, "--example"], check=True)
    # Both assignments type check. Rebuild the changed source so a digest
    # mismatch cannot stand in for the proof of the next-field ordinal.
    changed = work / "wrong_link.goose"
    changed.write_text(source.read_text().replace("[last].next", "[last].tag"))
    proof = examples / "parser"
    command = [ROOT / "gooxedo", "verify", changed, "parse_link", proof, "--contracts", proof / "conditions.json"]
    for options, goal in [(["--library"], "Laws.link"), (["--wasm", "-O2"], "Target.execution")]:
        run = subprocess.run([*command, *options], text=True, capture_output=True)
        if not run.returncode or f"Location: {goal}\n" not in run.stdout + run.stderr:
            raise AssertionError(f"unexpected verdict for changed list link: {run.stderr[-370:]}")
    print("Both source and Wasm checks rejected linking a different column.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with tempfile.TemporaryDirectory() as work:
            fixture(Path(work))
    for arg in sys.argv[1:]:
        path = Path(arg)
        receipt = json.loads(path.read_bytes())
        if "functions" in receipt:
            entries = [e for e in receipt["functions"] if e["function"] in CASES]
            assert {e["function"] for e in entries} == CASES.keys()
            for e in entries:
                check(member(path.parent, e["root"]).parent)
        else:
            check(path.parent)
