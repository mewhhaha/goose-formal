"""Reuse individual compiler checks from the successful run for the PR base.

The run and attempt come from GitHub, never from a PR-supplied cache. Each
job still publishes a complete, independently checked assignment. A miss
only increases the work. Never catch a failure of a newly attempted proof.
"""

import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ci_affected, ci_members, ci_proven
from trusted.contracts import unique_keys
from trusted.kernel import digest

PLAN = "examples/compiler.json"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def report(message):
    print(message, flush=True)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a") as summary:
            print(f"- {message}", file=summary)


def baseline(get, repo, base, parent, tree):
    """Prefer a fresh full run on main. A push may itself have skipped proofs."""
    runs = get(f"repos/{repo}/actions/workflows/proofs.yml/runs?head_sha={base}&per_page=30")
    for run in runs["workflow_runs"]:
        if (run["path"] == ci_proven.WORKFLOW and run["head_sha"] == base
                and run["head_branch"] == "main" and run["head_repository"]["full_name"] == repo
                and run["event"] in ("schedule", "workflow_dispatch", "push")
                and run["status"] == "completed" and run["conclusion"] == "success"):
            jobs = get(f"repos/{repo}/actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100")
            if any(j["name"] == "Compiler" and j["conclusion"] == "success" for j in jobs["jobs"]):
                return run["id"], run["run_attempt"]
    # A merged PR normally has the only copy of the checked members.
    run_id = ci_proven.find(get, repo, parent, base, tree)
    if run_id:
        run = get(f"repos/{repo}/actions/runs/{run_id}")
        if run["status"] == "completed" and run["conclusion"] == "success":
            return run_id, run["run_attempt"]
    return None


def document(path):
    return path.endswith(".md") and ("/" not in path or path.startswith("docs/"))


def local_input(path):
    return path.startswith("examples/") and path.endswith((".bend", ".json", ".goose", ".md")) or document(path)


def test_input(path):
    """Files of tests/ that single checks use. The others belong to CI itself."""
    return path.startswith("tests/") and not path.startswith("tests/ci_") or document(path)


def unaffected(before, after, graph):
    """Propagate changes through nested calls, including recursive groups."""
    if set(graph) != set(after) or not before.keys() <= after.keys():
        raise ValueError("incomplete call graph or removed function")
    callers = {name: set() for name in after}
    for name, targets in graph.items():
        for target in targets:
            callers[target].add(name)
    changed = {name for name in after if before.get(name) != after[name]}
    pending = list(changed)
    while pending:
        for caller in callers[pending.pop()] - changed:
            changed.add(caller)
            pending.append(caller)
    return after.keys() - changed


def whole_shards(same):
    """Only a download hint. Each worker still validates the actual artifact."""
    from tools import ci_compiler

    shards = ci_compiler.plan()
    names = [name for group in shards.values() for name in group]
    shards.update((f"regression-examples-{i}", group) for i, group in enumerate(ci_compiler.examples(names), 1))
    return [shard for shard, group in shards.items() if same.issuperset(group)]


def select_tests(env, paths, base):
    """Select the checks for a change that only touches tests and documents.

    Everything else is as it was on the base, whose run passed. That run may
    itself have selected checks for a change of the base before.
    """
    tests = [path for path in paths if path.startswith("tests/")]
    if tests:
        # A new plan may have other checks. Then this runs too much.
        chosen = ci_affected.select(ci_affected.at(base, git), ci_affected.at("HEAD", git), ci_affected.plan())
    else:
        chosen = dict(compiler=False, regression=[], examples=[])
    if not (source := verified(env, base)):
        report("No successful run for the exact base. Running every check.")
        return
    run, attempt = source
    report(f"Only tests and documents changed since base `{base}`, which passed in run {run}, attempt {attempt}.")
    shown = ", ".join(chosen["examples"][:20]) + (" and others" if len(chosen["examples"]) > 20 else "")
    report(f"Checks that can read a changed file: compiler {'yes' if chosen['compiler'] else 'no'}, "
           f"regression parts: {', '.join(chosen['regression']) or 'none'}, "
           f"functions: {len(chosen['examples'])}{' (' + shown + ')' if shown else ''}. Nothing else runs.")
    with open(env["GITHUB_OUTPUT"], "a") as output:
        print("selection=" + json.dumps(chosen, separators=(",", ":")), file=output)


def verified(env, base):
    parent = git("rev-parse", base + "^1").decode().strip()
    tree = git("rev-parse", base + "^{tree}").decode().strip()
    return baseline(ci_proven.request, env["GITHUB_REPOSITORY"], base, parent, tree)


def discover(env):
    if env.get("GITHUB_EVENT_NAME") != "pull_request" or env.get("GITHUB_BASE_REF") != "main":
        return
    base = env["BASE"]
    changed = [path for path in git("diff", "--no-renames", "--name-only", "-z", base, "HEAD").decode().split("\0") if path]
    if all(map(test_input, changed)):
        select_tests(env, changed, base)
        return
    if not all(map(local_input, changed)):
        report("Shared inputs changed. Checking every compiler function.")
        return
    graph = json.loads((Path(env["RUNNER_TEMP"]) / "dependencies.json").read_bytes(),
                       object_pairs_hook=unique_keys)
    before = snapshot(base)
    after = snapshot("HEAD")
    same = unaffected(before, after, graph)
    if not same:
        report("Every compiler function is affected.")
        return
    source = verified(env, base)
    if source:
        report(f"{len(same)} of {len(after)} compiler functions have unchanged inputs and callees.")
        run, attempt = source
        if not all(type(n) is int and n > 0 for n in source):
            raise ValueError("invalid run or attempt")
        with open(env["GITHUB_OUTPUT"], "a") as output:
            print("whole=" + json.dumps(whole_shards(same)), file=output)
            print("same=" + json.dumps(sorted(same), separators=(",", ":")), file=output)
            print(f"run={run}\nattempt={attempt}", file=output)
        report(f"Looking for compiler results from run {run}, attempt {attempt}, for base `{base}`.")
    else:
        report("No successful run for the exact base. Checking every compiler function.")


def key(value):
    return digest(json.dumps(value, sort_keys=True, allow_nan=False).encode())


def fingerprints(requests, paths):
    """Git tree IDs include optional files, shared scripts and family laws."""
    result = {}
    for request in requests:
        inputs = {}
        for field in ("proofs", "contracts"):
            if field not in request:
                continue
            path = Path("examples") / request[field]
            if not path.is_relative_to("examples") or ".." in path.parts or str(path) not in paths:
                raise ValueError("proof input outside the tracked examples")
            inputs[field] = paths[str(path)]
        name = request["function"]
        if name in result:
            raise ValueError("duplicate compiler function")
        result[name] = key([request, inputs])
    return result


def snapshot(revision):
    # Reject aliases even in parent directories. The tree object for a
    # symlink only covers its spelling, not the contents of its target.
    paths = {}
    for row in git("ls-tree", "-rzt", revision, "examples").split(b"\0"):
        if row:
            header, name = row.split(b"\t", 1)
            mode, _, oid = header.split()
            if mode not in (b"040000", b"100644", b"100755"):
                raise ValueError("non-regular example input")
            paths[name.decode()] = oid.decode()
    raw = git("show", f"{revision}:{PLAN}")
    requests = json.loads(raw, object_pairs_hook=unique_keys)
    return fingerprints(requests, paths)


def previous(shard, tools):
    """Read only the named, digest-checked download from the selected attempt."""
    if (os.environ.get("GITHUB_EVENT_NAME") != "pull_request"
            or os.environ.get("CI_BASE_DOWNLOAD") != "success"):
        return None
    ci_members._sha(tools)
    directory = Path(os.environ["RUNNER_TEMP"]) / "base-shard" / (os.environ["CI_BASE_PREFIX"] + shard)
    base = os.environ["BASE"]
    with ci_members._directory(directory) as folder:
        record = json.loads(ci_members._read(folder, "result.json"), object_pairs_hook=unique_keys)
    old = record["binding"]
    if (old["attempt"] != os.environ["CI_BASE_PREFIX"] or old["shard"] != shard
            or old["tree"] != git("rev-parse", base + "^{tree}").decode().strip()
            or old["toolchain"] != tools):
        raise ValueError("different base tree, shard or verified tools")
    plan = digest(git("show", f"{base}:{PLAN}"))
    if old["plan"] != plan or git("status", "--porcelain", "--untracked-files=normal", "--", "examples"):
        raise ValueError("plan or working inputs changed")
    same = json.loads(os.environ["CI_UNCHANGED"])
    if not isinstance(same, list) or not all(isinstance(name, str) for name in same):
        raise ValueError("invalid compiler selection")
    same = set(same)
    return directory, old["assignment"], record["result"], same


if __name__ == "__main__":
    discover(os.environ)
