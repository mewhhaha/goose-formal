"""Bind every assigned check to its same-attempt producer and expected input."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]
import ci_regression
from tools import ci_affected, ci_compiler, ci_incremental, ci_members
from trusted.contracts import unique_keys
from trusted.kernel import digest

INTERFACES = "regression-interfaces"
MACHINE = "regression-machine"
EXAMPLES = "regression-examples-"
# Shards of whole commands, with the names of what they check.
COMMANDS = {
    INTERFACES: ["interfaces-O0-O2", "fixed-source", "fixed-replay", "fixed-negatives", "extractor-control"],
    MACHINE: ["flat-memory", "bounds", "byte-machine"],
}


# Jobs of a PR or a push that do several shards, one after the other. Alone,
# much of their time would be the setup, and each would wait for a runner.
JOBS = {
    "regression-core": ["regression-core"],
    "regression-library": ["regression-library", "regression-rows"],
    "regression-frontend": ["regression-frontend"],
    "regression-partial": ["regression-agreed-1", "regression-agreed-2", "regression-agreed-3", "regression-arithmetic"],
    "regression-machine": [MACHINE, INTERFACES],
}


def assignments(lane):
    chosen = ci_affected.selection()
    if lane == "compiler":
        return ci_compiler.plan() if chosen is None or chosen["compiler"] else {}
    if lane == "regression":
        commands = {name: work for name, work in COMMANDS.items() if chosen is None or name in chosen["regression"]}
        jobs = {**ci_regression.plan(), **commands}
        if chosen and not set(chosen["regression"]) <= set(jobs):
            raise ValueError("selected an unknown regression shard")
        return jobs
    raise ValueError("unknown proof lane")


def jobs(lane):
    """The shards that each job of this run does."""
    shards = list(assignments(lane))
    if lane == "compiler" or os.environ.get("CI_JOBS") != "few":
        return {name: [name] for name in shards}
    fixed = {name: [shard for shard in group if shard in shards] for name, group in JOBS.items()}
    result = {name: group for name, group in fixed.items() if group}
    result.update((name, [name]) for name in shards if name.startswith(EXAMPLES))
    if sorted(shard for group in result.values() for shard in group) != sorted(shards):
        raise ValueError("a shard has no job or several")
    return result


def roots(lane, shard):
    """Where the checks of a shard start, for tools/ci_affected.py."""
    if lane == "compiler":
        return [dict()] # Only the final job runs files of tests/.
    checks = ci_affected.plan()
    if shard.startswith(EXAMPLES):
        return [checks[ci_affected.EXAMPLE + name] for name in assignments(lane)[shard]["roots"]]
    return [checks[shard]]


def prefix():
    return f"{os.environ['GITHUB_RUN_ID']}-{os.environ['GITHUB_RUN_ATTEMPT']}-"


def binding(lane, shard):
    assignment = assignments(lane)[shard]
    return dict(attempt=prefix(), tree=os.environ.get("CI_TESTED_TREE"),
                toolchain=os.environ.get("CI_TOOLCHAIN_SHA256"),
                context=ci_members._sha(os.environ["CI_CONTEXT_SHA256"]),
                tools=ci_members._sha(os.environ["CI_TOOLS_SHA256"]),
                plan=digest((ROOT / "examples/compiler.json").read_bytes()),
                shard=shard, assignment=assignment)


def output(key, value):
    with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
        print(f"{key}={value}", file=stream)


def incremental(lane, shard, original, folder):
    names = original["assignment"] if lane == "compiler" else original["assignment"]["roots"]
    with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
        members = Path(tmp) / "members"
        saved = None
        try:
            previous = ci_incremental.previous(shard, original["toolchain"])
            if previous:
                if lane == "compiler":
                    saved = ci_compiler.inherited(names, previous, members)
                else:
                    saved = ci_regression.inherited(shard, original["assignment"], previous)
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            ci_incremental.report(f"Cannot use base evidence ({type(error).__name__}). Checking the whole shard.")
        count = len(saved["reproduced" if lane == "compiler" else "roots"]) if saved else 0
        ci_incremental.report(f"{shard} reuses {count} of {len(names)} functions and checks {len(names) - count}.")
        if lane == "regression":
            return ci_regression.run(shard, saved)
        if saved:
            return ci_compiler.complete(names, folder / "members", saved, members)
        return ci_compiler.prove(names, folder / "members")


def run(lane, shard, folder):
    original = binding(lane, shard)
    folder.mkdir()
    if lane == "compiler" or shard.startswith(EXAMPLES):
        result = incremental(lane, shard, original, folder)
        if lane == "compiler":
            result = dict(result, diagnoses=ci_compiler.diagnose(shard))
    elif shard == INTERFACES:
        subprocess.run(["python3", "tools/ci_timing.py", "interfaces", "make", "interfaces"], check=True)
        subprocess.run(["bash", "tools/ci_serial.sh", "writers"], check=True)
        # Build the independent Clang control here and compare every planned model.
        subprocess.run(["python3", "tools/ci_timing.py", "extractors", "make", "compare-extractors"], check=True)
        result = COMMANDS[shard]
    elif shard == MACHINE:
        # The memory model against an engine, the rule for bounds checks against
        # labelled accesses, and receipts proved on memory bytes.
        for name in COMMANDS[shard]:
            subprocess.run(["python3", "tools/ci_timing.py", name, "python3", f"tests/{name.replace('-', '_')}.py"], check=True)
        result = COMMANDS[shard]
    else:
        result = ci_regression.run(shard)
    if binding(lane, shard) != original:
        raise ValueError("shard inputs changed")
    data = json.dumps(dict(binding=original, result=result)).encode()
    with (folder / "result.json").open("xb") as stream:
        stream.write(data)
    # One unique job output per matrix entry, independent of completion order.
    output(shard.replace("-", "_"), digest(data))


def collect(lane, directory, pins):
    jobs = assignments(lane)
    # A shard without a job in this run has an empty output.
    pins = {name: pin for name, pin in pins.items() if pin}
    expected = {prefix() + name for name in jobs}
    if (set(os.listdir(directory)) != expected
            or set(pins) != {name.replace("-", "_") for name in jobs}):
        raise ValueError("incomplete or unexpected proof jobs")
    parts = {}
    for name in jobs:
        folder = directory / (prefix() + name)
        inventory = {"result.json", "members"} if lane == "compiler" else {"result.json"}
        with ci_members._directory(folder) as src:
            if set(os.listdir(src)) != inventory:
                raise ValueError("unexpected shard files")
            pin = ci_members._sha(pins[name.replace("-", "_")])
            data = ci_members._read(src, "result.json", pin)
        record = json.loads(data, object_pairs_hook=unique_keys)
        if set(record) != {"binding", "result"} or record["binding"] != binding(lane, name):
            raise ValueError("mismatched shard provenance")
        parts[name] = (record["result"], folder)
    return parts


def regression(parts):
    for shard, names in COMMANDS.items():
        if shard in assignments("regression") and parts.pop(shard)[0] != names:
            raise ValueError(f"missing checks of {shard}")
    common = ci_regression.validate([value for value, _ in parts.values()])
    if common is None:
        print("Verified the selected tests. None of them uses an ordinary compiler example.")
        return
    # Rebuild this profile separately. The hosted compiler uses a different
    # maximum memory and region profile and cannot supply these receipts.
    cli = ci_compiler.cli
    goosew, compiler = cli.compiler()
    source = ci_compiler.GOOSE / "selfhost/main.goose"
    options, flags, ir = cli.checked_ir(goosew, source, 2)
    wasm = cli.compile_library(goosew, options, source)
    _, bend = cli.identify("bend", "version", "bend 2.0.41")
    expected = dict(flags=flags, goosew=compiler, bend=bend, bendtt=dict(sha256=digest(cli.kernel_path().read_bytes())),
                    extractor_sha256=digest(cli.extractor.command(len(ir))[0].read_bytes()), ir_sha256=digest(ir), wasm_sha256=digest(wasm),
                    sources_sha256={name: digest(Path(name).read_bytes()) for name in json.loads(ir)["sources"]})
    cli.compare(expected, common, "regression compiler inputs")
    jobs = ci_regression.plan()
    print(f"Verified {sum(len(group['roots']) for group in jobs.values())} ordinary compiler examples, "
          f"{sum(len(group['work']) for group in jobs.values())} total test assignments, interfaces and writers.")


def main(args):
    if not __debug__:
        raise RuntimeError("Python assertions are disabled")
    if args == ["plan"]:
        output("compiler", json.dumps(list(jobs("compiler"))))
        # The runtime checks of the compiler's functions wait for the proofs.
        names = list(jobs("regression"))
        output("regression", json.dumps([name for name in names if not name.startswith(EXAMPLES)]))
        output("examples", json.dumps([name for name in names if name.startswith(EXAMPLES)]))
        return
    if args[0] == "verdicts":
        # An example job looks up the proofs of its own functions.
        number = int(args[1].rpartition("-")[2]) - 1
        owners = "*" if ci_affected.selection() else str(number // ci_compiler.EXAMPLES + 1)
        output("verdicts", "{memo,shared}-compiler-" + owners)
        return
    if args[0] == "covered":
        # If the base did the same shard, its results are all this job needs.
        shard = args[1]
        folder = Path(os.environ["RUNNER_TEMP"]) / "base-shard" / (os.environ["CI_BASE_PREFIX"] + shard)
        try:
            old = json.loads((folder / "result.json").read_bytes())["binding"]["assignment"]
        except FileNotFoundError:
            return # A base from before these folders. The verdicts still help.
        if old == json.loads(json.dumps(assignments("compiler" if shard.startswith("compiler-") else "regression")[shard])):
            with open(os.environ["GITHUB_ENV"], "a") as stream:
                print("CI_MEMO_REUSE=false", file=stream)
        return
    op, lane, *names = args
    if op == "run":
        name, = names
        outgoing = Path(os.environ["RUNNER_TEMP"]) / "outgoing"
        outgoing.mkdir()
        for shard in jobs(lane)[name]:
            with ci_affected.watch(roots(lane, shard)):
                run(lane, shard, outgoing / (prefix() + shard))
    elif op == "check" and not names:
        pins = json.loads(os.environ["CI_SHARD_OUTPUTS"], object_pairs_hook=unique_keys)
        examples = json.loads(os.environ.get("CI_EXAMPLE_OUTPUTS", "{}"), object_pairs_hook=unique_keys)
        if pins.keys() & examples.keys():
            raise ValueError("duplicate shard outputs")
        pins.update(examples)
        parts = collect(lane, Path(os.environ["RUNNER_TEMP"]) / "incoming", pins)
        if lane == "regression":
            regression(parts)
        else:
            with ci_affected.watch([ci_affected.plan()["compiler"]]):
                ci_compiler.check(parts)
    else:
        raise ValueError("unexpected gate operation")


if __name__ == "__main__":
    main(sys.argv[1:])
