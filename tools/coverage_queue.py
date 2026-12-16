"""List remaining compiler proofs and their dependencies for planning only."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.milestones import read_report
from trusted.capture import capture_root
from trusted.kernel import digest
from trusted.layout import checked_indices, layout
from trusted.wasm import decode, sequence


def instructions(binary, index):
    if index is None:
        return None, "no ordinary body"
    reader, _, _ = binary.body(index)
    size = len(reader.data) - reader.i
    try:
        # Only scan the instruction stream. Skip callee resolution and skip
        # static image annotations, which require an actual source capture.
        sequence(reader, lambda _: None)
        reader.done()
    except (ValueError, RecursionError) as error:
        return size, str(error)
    return size, ""


def backend(row, ir, indices, binary):
    """Try the same call, image and ABI checks as a proof request.

    Only revisit successful source projections from the full report.
    A successful decode says nothing about the remaining proof obligations.
    """
    if row["failure"] is not None:
        return "untried", ""
    try:
        captured = capture_root(ir, row["root"])
        decode(ir, captured, Path(row["module"]), indices, binary)
    except (ValueError, RecursionError) as error:
        return "blocked", str(error)
    return "decoded", ""


def load_build(report, module):
    ir_hash, _, verified = read_report(report)
    archive = json.loads(module.read_bytes())
    if (archive["ir_sha256"] != ir_hash or archive["optimization"] != 2 or
            {f["function"] for f in archive["functions"]} != verified):
        raise ValueError("expected the matching -O2 module for this full report")

    def read(name, key):
        data = (module.parent / name).read_bytes()
        if digest(data) != archive[key]:
            raise ValueError(f"{name} digest mismatch")
        return data

    binary = layout(read("Module.wasm", "wasm_sha256"))
    ir = json.loads(read("Checked.json", "ir_sha256"))
    indices = checked_indices(ir, binary, json.loads(read("Stats.json", "stats_sha256")))
    return archive, ir, binary, indices


def queue(report, module):
    _, ir, binary, indices = load_build(report, module)
    rows = {r["root"]: r for r in json.loads(report.read_bytes())["functions"]}
    missing = {i for i, r in rows.items() if not r["replayed"]}
    needs = {i: missing.intersection(rows[i]["callees"]) for i in missing}
    sole = Counter(next(iter(ds)) for ds in needs.values() if len(ds) == 1)
    blocked = Counter(rows[i]["blocker"] for i in missing if rows[i]["blocker"] != i)
    for i in missing:
        row = rows[i]
        size, error = instructions(binary, indices.get(i))
        stage, reason = backend(row, ir, indices, binary)
        outside = set(row["callees"]) - rows.keys()
        other = set(row["other_calls"]) - {"builtin"}
        yield dict(root=i, function=row["function"], file=Path(row["module"]).name, line=row["line"],
                   missing_callees=len(needs[i]),
                   needs=" ".join(sorted(rows[d]["function"] for d in needs[i])),
                   outside_or_unresolved=bool(outside or other),
                   instruction_bytes=size, scan_error=error,
                   backend=stage, backend_error=reason,
                   missing_callers=len(missing.intersection(row["callers"])),
                   sole_missing_for=sole[i], first_blocker_for=blocked[i],
                   failure=row["failure"], blocker=row["blocker"])


def priority(row):
    # Within each dependency band, prefer a successful full decode over
    # an instruction scan, which does not check the ABI or static views.
    size = row["instruction_bytes"]
    return (row["missing_callees"], row["outside_or_unresolved"], row["backend"] != "decoded",
            bool(row["backend_error"] or row["scan_error"]),
            size is None or size > 256, -row["sole_missing_for"], -row["first_blocker_for"],
            size or 0, row["root"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("module", type=Path)
    args = parser.parse_args()
    pending = sorted(queue(args.report, args.module), key=priority)
    if pending:
        writer = csv.DictWriter(sys.stdout, fieldnames=pending[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(pending)
