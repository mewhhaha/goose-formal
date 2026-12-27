"""Check the compiler's life_set_live with separate and inlined dirty calls."""
import json
import os
import subprocess
import sys

import check


def check_profile(folder, level):
    from pair_writes import check_live

    receipt = folder / "receipt.json"
    print(f"-O{level} {receipt}", flush=True)
    record = json.loads(receipt.read_bytes())
    assert record["wasm"]["optimization"] == level
    required = {"translation", "preservation", "total", "satisfiable", "execution", "compiled", "certified"}
    assert required <= record["checks"].keys()
    assert set(record["claims"]) == {"set_live", "scannable"}
    subprocess.run(["node", check.ROOT / "tests/wasm.mjs", folder], check=True)
    check_live(folder)
    return record["ir_sha256"], record["contracts"], record["claims"]


def main(tree):
    check.configure(os.environ.get("GOOSEW", "goosew"), tree)
    name = "life_set_live"
    proofs = []
    for level in (0, 2):
        folders = check.batch(check.SELFHOST / "main.goose", check.COMPILER_PLAN, [name], optimization=level)
        proofs.append(check_profile(folders[name], level))
    assert proofs[0] == proofs[1], "the profiles must prove the same claims under the same conditions"


if __name__ == "__main__":
    main(sys.argv[1])
