"""Runtime pilots for by-value pushes before they enter the compiler proof plan."""

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools.coverage_queue import load_build


def check(report, module):
    archive, _, binary, indices = load_build(report, module)
    roots = {f["function"]: f["root"] for f in archive["functions"] + archive["unproved"]}
    cases = {}
    for name in ("parse_append_node", "add_type"):
        root = roots[name]
        _, signature, body = binary.body(indices[root])
        assert signature == (b"\x7f\x7f", b"\x7e")
        cases[name] = body
    subprocess.run(["node", "--input-type=module", "-e", """
        import {readFileSync} from "node:fs";
        import {checkRecordArgument} from "./tests/row_push.mjs";
        const code = readFileSync(process.argv[1]);
        for (const [name, body] of Object.entries(JSON.parse(process.argv[2]))) {
          checkRecordArgument(code, name, body);
        }
    """, module.resolve().parent / "Module.wasm", json.dumps(cases)], cwd=ROOT, check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
