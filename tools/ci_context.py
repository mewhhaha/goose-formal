"""Bind this checkout and the compiler pin to one GitHub Actions attempt."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
GOOSE = ROOT.parent / "goose-to-wasm"
ROLES = ("BASE", "CHANGE_HEAD", "GITHUB_SHA", "GOOSE_REVISION")


def revisions(env, head, parents, compiler):
    commits = {key: env[key] for key in ROLES}
    if any(not re.fullmatch("[0-9a-f]{40}", value) for value in (*commits.values(), env["GITHUB_WORKFLOW_SHA"])):
        raise ValueError("expected full commit IDs")
    if head != commits["GITHUB_SHA"] or compiler != commits["GOOSE_REVISION"]:
        raise ValueError("unexpected checkout")
    if env["GITHUB_EVENT_NAME"] == "pull_request":
        if parents != [commits["BASE"], commits["CHANGE_HEAD"]]:
            raise ValueError("expected synthetic merge of the event base and head")
    elif env["GITHUB_EVENT_NAME"] == "push":
        if env["GITHUB_REF"] != "refs/heads/main" or head != commits["CHANGE_HEAD"]:
            raise ValueError("expected pushed main commit")
    else:
        raise ValueError("unexpected event")
    return commits


def bootstrap_mode(env):
    # Case-sensitive opt-in on one same-repository PR branch. Main stays serial.
    if (env["GITHUB_EVENT_NAME"] == "pull_request" and env["GITHUB_HEAD_REF"] == "astra/qualify-split-readiness"
            and env["CI_HEAD_REPOSITORY"] == env["GITHUB_REPOSITORY"]):
        return "split"
    return "serial"


def context(env, commits, trees):
    fields = ("GITHUB_REPOSITORY", "GITHUB_EVENT_NAME", "GITHUB_REF", "GITHUB_WORKFLOW_SHA",
              "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")
    run = {key: env[key] for key in fields}
    if not all(run.values()) or any(not re.fullmatch("[1-9][0-9]*", run[key]) for key in fields[-2:]):
        raise ValueError("invalid run identity")
    data = json.dumps(dict(run=run, commits=commits, trees=trees, bootstrap=bootstrap_mode(env)), sort_keys=True).encode()
    digest = sha256(data).hexdigest()
    if "CI_EXPECTED_CONTEXT" in env and env["CI_EXPECTED_CONTEXT"] != digest:
        raise ValueError("checkout or run does not match readiness")
    return digest


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def main(env):
    commits = revisions(env, git(ROOT, "rev-parse", "HEAD"), git(ROOT, "show", "-s", "--format=%P", "HEAD").split(),
                        git(GOOSE, "rev-parse", "HEAD"))
    trees = {key: git(GOOSE if key == "GOOSE_REVISION" else ROOT, "rev-parse", "--verify", commit + "^{tree}")
             for key, commit in commits.items()}
    digest = context(env, commits, trees)
    report = [f"Testing run {env['GITHUB_RUN_ID']} attempt {env['GITHUB_RUN_ATTEMPT']}"]
    report.extend(f"- {key} commit `{commit}` tree `{trees[key]}`" for key, commit in commits.items())
    print(*report, sep="\n")
    with open(env["GITHUB_STEP_SUMMARY"], "a") as summary:
        print(*report, sep="\n", file=summary)
    with open(env["GITHUB_ENV"], "a") as output:
        print(f"CI_CONTEXT_SHA256={digest}", file=output)
        print(f"CI_BOOTSTRAP={bootstrap_mode(env)}", file=output)
    with open(env["GITHUB_OUTPUT"], "a") as output:
        print(f"context={digest}", file=output)


if __name__ == "__main__":
    main(os.environ)
