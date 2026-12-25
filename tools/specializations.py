"""Recheck generated callees of replayed compiler functions."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.coverage_queue import load_build
from trusted import modulecheck
from trusted.capture import behind_rows
from trusted.specializations import checked_json, check_variant


def inspect_calls(report, module, archive, ir, binary, indices):
    members = {item["root"]: item for item in archive["functions"]}
    callers = defaultdict(set)
    for root, item in members.items():
        path = modulecheck.member(module.parent, root)
        receipt = checked_json(path, item["receipt_sha256"])
        captured = checked_json(path.parent / "capture.json", receipt["artifacts_sha256"]["capture.json"])
        covered = behind_rows(captured)  # Only the caller's proof covers these queries.
        for fn in captured["functions"][1:]:
            if fn["root"] not in members and fn["root"] not in covered:
                callers[fn["root"]].add(root)
    reported = {(r["root"], call["root"]): call for r in json.loads(report.read_bytes())["functions"]
                for call in r.get("captured_calls", []) if call["status"] in ("outside plan", "specialization")}
    modulecheck.same({(caller, root) for root, uses in callers.items() for caller in uses},
                     set(reported), "outside-plan calls")
    results = []
    for root, uses in sorted(callers.items()):
        proof = check_variant(ir, binary, indices, archive, members, module.parent, root)
        origin = proof["origin"]
        for caller in uses:
            call = reported[caller, root]
            if call["status"] == "specialization":
                modulecheck.same(origin, call["origin"], "reported specialization origin")
        if "proof_sha256" not in proof:
            proof["function"] = members[origin]["function"]
        results.append(dict(proof, wasm_index=indices[root], callers=sorted(uses)))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("module", type=Path)
    args = parser.parse_args()
    print(json.dumps(inspect_calls(args.report, args.module, *load_build(args.report, args.module)), indent=2))
