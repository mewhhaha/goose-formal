"""Find a successful PR run that already checked this exact pushed main tree."""

import json
import os
import subprocess
import urllib.parse
import urllib.request

WORKFLOW = ".github/workflows/proofs.yml"


def name(base, tree):
    return f"proven-{base}-{tree}"


def matches(run, pulls, repository, sha):
    """The run must belong to the PR that produced this very commit."""
    heads = {pull["head"]["sha"] for pull in pulls
             if pull["merged_at"] and pull["merge_commit_sha"] == sha and pull["base"]["ref"] == "main"}
    return (run["path"] == WORKFLOW and run["event"] == "pull_request"
            and run["status"] == "completed" and run["conclusion"] == "success"
            and (run["head_repository"] or {}).get("full_name") == repository and run["head_sha"] in heads)


def find(get, repository, base, sha, tree):
    """Return the run ID, or None when this push needs its own full gate."""
    query = urllib.parse.urlencode(dict(name=name(base, tree), per_page=100))
    artifacts = get(f"repos/{repository}/actions/artifacts?{query}")["artifacts"]
    pulls = get(f"repos/{repository}/commits/{sha}/pulls") if artifacts else []
    for artifact in artifacts:
        if artifact["name"] != name(base, tree) or artifact["expired"]:
            continue
        run = get(f"repos/{repository}/actions/runs/{artifact['workflow_run']['id']}")
        if matches(run, pulls, repository, sha):
            return run["id"]
    return None


def request(path):
    headers = {"Accept": "application/vnd.github+json", "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"]}
    with urllib.request.urlopen(urllib.request.Request("https://api.github.com/" + path, headers=headers),
                                timeout=30) as response:
        return json.load(response)


def main():
    sha = os.environ["GITHUB_SHA"]
    tree = subprocess.check_output(["git", "rev-parse", "--verify", sha + "^{tree}"], text=True).strip()
    # The base matters too. The gate rejects coverage lost relative to it.
    run = find(request, os.environ["GITHUB_REPOSITORY"], os.environ["BASE"], sha, tree)
    message = (f"Tree `{tree}` already passed the complete gate in run {run}." if run
               else f"No completed PR run covers tree `{tree}` on this base. Running the complete gate.")
    print(message)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
        print(message, file=summary)
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"run={run or ''}", file=output)
        print(f"hit={'true' if run else 'false'}", file=output)


if __name__ == "__main__":
    main()
