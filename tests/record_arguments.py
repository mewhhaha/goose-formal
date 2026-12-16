"""Check by-value push receipts, or run the runtime pilot on an older build."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools.coverage_queue import load_build
from row_push import ROW_ARGUMENTS, check_row_argument


def certified(module):
    roots = {f["function"]: f["root"] for f in json.loads(module.read_bytes())["functions"]}
    with tempfile.TemporaryDirectory() as work:
        for name in ROW_ARGUMENTS:
            check_row_argument(Path(work), module.parent / f"function-{roots[name]}", name)


def check(report, module):
    archive, _, binary, indices = load_build(report, module)
    roots = {f["function"]: f["root"] for f in archive["functions"] + archive["unproved"]}
    cases = {}
    for name in ROW_ARGUMENTS:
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
    if len(sys.argv) == 2:
        certified(Path(sys.argv[1]))
    else:
        check(Path(sys.argv[1]), Path(sys.argv[2]))
