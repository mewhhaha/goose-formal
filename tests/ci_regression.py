"""Run one isolated part of tests/check.py, or print the full regression plan."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import check
from tools import ci_affected, ci_compiler
from trusted.contracts import unique_keys


GROUPS = {
    # These take longest, so they are first in line for a runner.
    "regression-agreed-1": (check.agreed_1,),
    "regression-agreed-2": (check.agreed_2,),
    "regression-agreed-3": (check.agreed_3,),
    "regression-core": (check.core_checks, check.final_checks),
    "regression-arithmetic": (check.arithmetic_checks,),
    "regression-library": (check.library_checks, check.wasm_functions),
    "regression-frontend": (check.frontend_suite, check.writer_checks,
                            check.growth, check.moved_loads, check.compiler_reads, check.interner),
    "regression-rows": (check.row_push,),
}
# Each of these runs one thing after the other, so they can share the processors.
SHORT = (check.growth, check.moved_loads, check.compiler_reads, check.interner)
FLAGS = ["--library", "-O2", "--check", "--dump-ir"]
INPUTS = ("flags", "ir_sha256", "sources_sha256", "extractor_sha256", "goosew", "bend", "bendtt")


def plan():
    """Describe the work of this run without configuring tools or executing any checks."""
    jobs = full_plan()
    chosen = ci_affected.selection()
    if chosen is None:
        return jobs
    names = [name for shard in jobs.values() for name in shard["roots"]]
    if not set(chosen["examples"]) <= set(names):
        raise ValueError("selected an unknown compiler example")
    result = {shard: jobs[shard] for shard in GROUPS if shard in chosen["regression"]}
    requests = json.loads(check.COMPILER_PLAN.read_bytes(), object_pairs_hook=unique_keys)
    selected = [r["function"] for r in requests if r["function"] in chosen["examples"]]
    return {**result, **example_shards(ci_compiler.few(selected))}


def full_plan():
    serial = (*check.STANDARD_CHECKS, *check.SELFHOST_CHECKS, check.final_checks)
    if Counter(fn for group in GROUPS.values() for fn in group) != Counter(serial):
        raise ValueError("regression groups do not match the serial suite")
    result = {key: {"work": [fn.__name__ for fn in group], "roots": []}
              for key, group in GROUPS.items()}

    requests = json.loads(check.COMPILER_PLAN.read_bytes(), object_pairs_hook=unique_keys)
    names = [r["function"] for r in requests]
    if (any(not isinstance(name, str) or not name.strip() for name in names)
            or len(set(names)) != len(names) or any("params" in r for r in requests)):
        raise ValueError("compiler examples require unique function names without overload selectors")
    if any(name not in names for name, *_ in check.COMPILER_CASES):
        raise ValueError("missing compiler example required by a regression check")
    # Use the partition of the proofs, whose verdicts these jobs look up.
    # Keep the original plan order in a shard.
    result.update(example_shards(ci_compiler.examples(names)))

    ids = [item for shard in result.values() for item in shard["work"]]
    roots = [name for shard in result.values() for name in shard["roots"]]
    if Counter(roots) != Counter(names):
        raise ValueError("incomplete compiler example partition")
    if len(set(ids)) != len(ids) or any(not shard["work"] for shard in result.values()):
        raise ValueError("duplicate work or empty regression shard")
    return result


def example_shards(parts):
    result = {}
    for i, roots in enumerate(parts, 1):
        work = [f"compiler_runtime:{name}" for name in roots]
        work.extend(f"{case.__name__}:{name}" for name, case, *_ in check.COMPILER_CASES if name in roots)
        result[f"regression-examples-{i}"] = {"work": work, "roots": roots}
    return result


def check_identity(value):
    if (not isinstance(value, dict) or set(value) != {*INPUTS, "wasm_sha256"}
            or value["flags"] != FLAGS or not isinstance(value["sources_sha256"], dict)
            or not value["sources_sha256"]):
        raise ValueError("invalid compiler example profile")
    hashes = [value["ir_sha256"], value["wasm_sha256"], value["extractor_sha256"],
              *value["sources_sha256"].values()]
    for name in ("goosew", "bend", "bendtt"):
        tool = value[name]
        fields = {"sha256"} if name == "bendtt" else {"sha256", "version"}
        if (not isinstance(tool, dict) or set(tool) != fields
                or ("version" in fields and (not isinstance(tool["version"], str) or not tool["version"]))):
            raise ValueError(f"invalid tool identity for {name}")
        hashes.append(tool["sha256"])
    if any(not isinstance(sha, str) or not re.fullmatch("[0-9a-f]{64}", sha) for sha in hashes):
        raise ValueError("invalid compiler example digest")


def identity(folders):
    """The aggregator also compares these inputs across all compiler example jobs."""
    common = None
    for name, folder in folders.items():
        receipt = json.loads((folder / "receipt.json").read_bytes(), object_pairs_hook=unique_keys)
        current = {key: receipt[key] for key in INPUTS}
        current["wasm_sha256"] = receipt["artifacts_sha256"]["Module.wasm"]
        if receipt["function"] != name:
            raise ValueError("unexpected compiler example")
        if common is not None and current != common:
            raise ValueError("compiler examples do not share the same compilation inputs")
        common = current
    check_identity(common)
    return common


def validate(results):
    """Check exact per-job evidence and one common compilation across the entire plan."""
    pending = plan()
    common = None
    for result in results:
        expected = pending.pop(result["shard"], None)
        if expected is None:
            raise ValueError("duplicate or unknown regression shard")
        fields = {"shard", "work", "roots"}
        if expected["roots"]:
            fields.add("identity")
            current = result.get("identity")
            check_identity(current)
            if common is not None and current != common:
                raise ValueError("compiler example shards disagree on compilation inputs")
            common = current
        if set(result) != fields or any(result[key] != expected[key] for key in expected):
            raise ValueError("unexpected regression work or roots")
    if pending:
        raise ValueError(f"missing regression shards: {sorted(pending)}")
    return common


def inherited(shard, expected, previous):
    """Reuse a runtime only together with all of its follow-up cases."""
    _, assignment, result, same = previous
    check_identity(result["identity"])
    if result != {"shard": shard, **assignment, "identity": result["identity"]}:
        raise ValueError("base examples disagree with their assignment")
    keep = set(expected["roots"]) & same & set(assignment["roots"])
    work = [case for case in expected["work"] if case.split(":", 1)[1] in keep]
    if not keep or any(case not in assignment["work"] for case in work):
        return None
    return dict(roots=keep, work=work, identity=result["identity"])


def run(shard, saved=None):
    if not __debug__:
        raise RuntimeError("regression checks require Python assertions")
    original = check.COMPILER_PLAN.read_bytes()
    expected = plan()[shard]
    check.configure(os.environ["GOOSEW"], os.environ["SELFHOST"])
    if not (check.SELFHOST / "main.goose").is_file():
        raise ValueError("missing selfhost checkout")
    result = {"shard": shard, "work": [], "roots": []}
    with tempfile.TemporaryDirectory(prefix=f"{shard}-") as directory:
        work = Path(directory)
        if shard in GROUPS:
            short = [fn for fn in GROUPS[shard] if fn in SHORT]
            for fn in GROUPS[shard]:
                if fn not in short:
                    fn(work)
            check.overlapping(work, [(fn, work) for fn in short])
            result["work"] = [fn.__name__ for fn in GROUPS[shard]]
        else:
            retained = saved["roots"] if saved else set()
            pending = [name for name in expected["roots"] if name not in retained]
            done = []
            if pending:
                folders, done = check.compiler_examples(work, pending,
                                                        ci_compiler.runtime)
                if list(folders) != pending:
                    raise ValueError("wrong fresh compiler examples")
                result["identity"] = identity(folders)
            if saved:
                if result.setdefault("identity", saved["identity"]) != saved["identity"]:
                    raise ValueError("base and fresh examples disagree on compilation inputs")
                done.extend(saved["work"])
            if Counter(done) != Counter(expected["work"]):
                raise ValueError("incomplete or duplicate compiler example checks")
            result.update(expected)
    if original != check.COMPILER_PLAN.read_bytes() or any(result[key] != expected[key] for key in expected):
        raise ValueError("regression work did not match the original plan")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shard", nargs="?", choices=plan())
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.shard is None and args.output is None:
        print(json.dumps(plan()))
    elif args.shard is None or args.output is None:
        parser.error("provide both SHARD and --output to execute a regression shard")
    else:
        result = run(args.shard)
        with args.output.open("x") as stream:
            json.dump(result, stream)


if __name__ == "__main__":
    main()
