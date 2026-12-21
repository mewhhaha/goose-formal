"""Verify event parent checks and binding to one workflow attempt."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.ci_context import bootstrap_mode, context, revisions


BASE, HEAD, MERGE, GOOSE = (c * 40 for c in "abcd")
PR = dict(BASE=BASE, CHANGE_HEAD=HEAD, GITHUB_SHA=MERGE, GOOSE_REVISION=GOOSE,
          GITHUB_HEAD_REF="feature", CI_HEAD_REPOSITORY="owner/repo",
          GITHUB_WORKFLOW_SHA=MERGE, GITHUB_EVENT_NAME="pull_request", GITHUB_REF="refs/pull/1/merge",
          GITHUB_REPOSITORY="owner/repo", GITHUB_RUN_ID="10", GITHUB_RUN_ATTEMPT="1")


class Context(unittest.TestCase):
    def test_split_opt_in(self):
        selected = dict(PR, GITHUB_HEAD_REF="astra/qualify-split-readiness")
        self.assertEqual(bootstrap_mode(selected), "split")
        self.assertEqual(bootstrap_mode(PR), "serial")
        for change in (dict(GITHUB_HEAD_REF=selected["GITHUB_HEAD_REF"].upper()),
                       dict(CI_HEAD_REPOSITORY="fork/repo"), dict(GITHUB_EVENT_NAME="push")):
            self.assertEqual(bootstrap_mode(selected | change), "serial")

    def test_proposed_merge(self):
        parents = [BASE, HEAD]
        self.assertEqual(revisions(PR, MERGE, parents, GOOSE)["CHANGE_HEAD"], HEAD)
        for wrong in ([], [HEAD], [HEAD, BASE], [BASE, BASE], [*parents, MERGE]):
            with self.assertRaises(ValueError):
                revisions(PR, MERGE, wrong, GOOSE)
        for change in (dict(BASE=""), dict(GITHUB_SHA=HEAD), dict(GOOSE_REVISION=HEAD),
                       dict(GITHUB_WORKFLOW_SHA=""), dict(GITHUB_EVENT_NAME="unknown")):
            with self.assertRaises(ValueError):
                revisions(PR | change, MERGE, parents, GOOSE)

    def test_main(self):
        push = dict(PR, GITHUB_SHA=HEAD, GITHUB_REF="refs/heads/main", GITHUB_EVENT_NAME="push")
        self.assertEqual(revisions(push, HEAD, [BASE], GOOSE)["GITHUB_SHA"], HEAD)
        for change in (dict(GITHUB_REF="refs/heads/other"), dict(CHANGE_HEAD=MERGE)):
            with self.assertRaises(ValueError):
                revisions(push | change, HEAD, [BASE], GOOSE)

    def test_consumer(self):
        commits = revisions(PR, MERGE, [BASE, HEAD], GOOSE)
        trees = {key: "0" * 40 for key in commits}
        digest = context(PR, commits, trees)
        consumer = dict(PR, CI_EXPECTED_CONTEXT=digest)
        self.assertEqual(context(consumer, commits, trees), digest)
        for change in (dict(CI_EXPECTED_CONTEXT=""), dict(GITHUB_REPOSITORY="owner/other"),
                       dict(GITHUB_HEAD_REF="astra/qualify-split-readiness"),
                       dict(GITHUB_RUN_ID="11"), dict(GITHUB_RUN_ATTEMPT="2"),
                       dict(GITHUB_WORKFLOW_SHA=HEAD), dict(GITHUB_REF="refs/pull/2/merge")):
            with self.assertRaises(ValueError):
                context(consumer | change, commits, trees)
        for key in commits:
            with self.assertRaises(ValueError):
                context(consumer, commits | {key: "1" * 40}, trees)
            with self.assertRaises(ValueError):
                context(consumer, commits, trees | {key: "1" * 40})


if __name__ == "__main__":
    unittest.main()
