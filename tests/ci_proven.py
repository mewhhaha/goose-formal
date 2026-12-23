"""Check when a pushed tree may rely on the PR run that tested it."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import ci_proven as ci

REPO, BASE, SHA, TREE, HEAD = "owner/repo", "a" * 40, "b" * 40, "c" * 40, "d" * 40


class Proven(unittest.TestCase):
    def setUp(self):
        self.artifact = dict(name=ci.name(BASE, TREE), expired=False, workflow_run=dict(id=7))
        self.run_ = dict(id=7, path=ci.WORKFLOW, event="pull_request", status="completed", conclusion="success",
                         head_repository=dict(full_name=REPO), head_sha=HEAD)
        self.pull = dict(head=dict(sha=HEAD), base=dict(ref="main"), merge_commit_sha=SHA, merged_at="2026-01-01")

    def find(self, artifact={}, run={}, pull={}):
        def get(path):
            if "/actions/artifacts?" in path:
                return dict(artifacts=[self.artifact | artifact])
            if path.endswith("/pulls"):
                return [deepcopy(self.pull) | pull]
            self.assertTrue(path.endswith("/actions/runs/7"))
            return self.run_ | run
        return ci.find(get, REPO, BASE, SHA, TREE)

    def test_match(self):
        self.assertEqual(self.find(), 7)

    def test_no_artifact(self):
        self.assertIsNone(ci.find(lambda path: dict(artifacts=[]), REPO, BASE, SHA, TREE))

    def test_rejected(self):
        for artifact in (dict(expired=True), dict(name=ci.name("e" * 40, TREE)), dict(name=ci.name(BASE, "e" * 40))):
            self.assertIsNone(self.find(artifact=artifact))
        for run in (dict(conclusion="failure"), dict(conclusion=None, status="in_progress"), dict(event="push"),
                    dict(path=".github/workflows/other.yml"), dict(head_sha="e" * 40),
                    dict(head_repository=dict(full_name="fork/repo")), dict(head_repository=None)):
            with self.subTest(run=run):
                self.assertIsNone(self.find(run=run))
        for pull in (dict(merged_at=None), dict(merge_commit_sha="e" * 40), dict(base=dict(ref="other"))):
            with self.subTest(pull=pull):
                self.assertIsNone(self.find(pull=pull))


if __name__ == "__main__":
    unittest.main()
