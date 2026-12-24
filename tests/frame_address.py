"""Check the writer of a frame address, which calls two writers and stores a flag."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm
from emission_calls import statements

# The proof writes the body out with a variable for each callee, so an
# edited body has to fail where that text is compared with the module.
CHANGES = [
    ("the flag cleared", "41012103", "41002103"), ("another flag", "41bc016a410110fd17", "41bd016a410110fd17"),
    ("another slot", "41ac016a410810fd17", "41f3006a410810fd17"), ("write instead of the read", "10e50e", "10e60e"),
    ("constant into the events", "41056a410410fd17", "41006a410410fd17"), ("another operation", "42ea0010eb0e", "42eb0010eb0e"),
    ("the other branch first", "4200510d00", "4200520d00"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    ir, root, body = checked_rows(folder)
    nodes, fields, emission = ir["nodes"], body.projected["fields"], body.emission
    assert [call["kind"] for call in emission["calls"]] == ["record", "constant"] and emission["stores"] == [35]
    flag, read, write = statements(ir, root)
    code = nodes[write["first"]]
    # A write to the table of events or to the record itself, and a
    # statement that runs in a circle.
    reject_ir(ir, root, [(code, "symbol", fields[emission["events"]]), (code, "left", code["id"]),
                         (nodes[read["first"]], "symbol", code["symbol"]), (flag, "next", flag["id"])])
    subprocess.run(["node", Path(__file__).with_name("emission_calls.mjs"), folder], check=True)
    reject_wasm(folder, receipt, CHANGES, "is_code", isolated=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Path(sys.argv[1]).resolve())
