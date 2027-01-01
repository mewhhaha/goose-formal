"""Check incremental selection and evidence handling without a proof toolchain."""

import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import check_calls, ci_compiler, ci_gate, ci_incremental as ci, ci_members
from trusted import modulecheck
from trusted.kernel import VERDICT, digest


class Selection(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(ci, "report"))

    def test_append_keeps_old_assignments(self):
        names = [r["function"] for r in json.loads((ci.ROOT / ci.PLAN).read_bytes())]
        before = ci_compiler.partition(names)
        after = ci_compiler.partition(names + ["new_function"])
        self.assertEqual(before, {name: after[name] for name in names})

    def test_only_complete_shards_can_avoid_the_large_verdict_download(self):
        plan = {"compiler-1": ["a", "b"], "compiler-2": ["c"]}
        with (patch.object(ci_compiler, "plan", return_value=plan),
              patch.object(ci_compiler, "examples", return_value=list(plan.values()))):
            self.assertEqual(ci.whole_shards({"a", "c"}), ["compiler-2", "regression-examples-2"])

    def test_changed_leaf_invalidates_transitive_and_recursive_callers(self):
        graph = {"a": ["b"], "b": ["a", "c"], "c": ["leaf"], "leaf": [], "other": []}
        old = dict.fromkeys(graph, "old")
        self.assertEqual(ci.unaffected(old, old, graph), graph.keys())
        self.assertEqual(ci.unaffected(old, dict(old, leaf="new"), graph), {"other"})
        with self.assertRaises(ValueError):
            ci.unaffected(old, old, {})
        with self.assertRaises(ValueError):
            ci.unaffected(dict(old, removed="old"), old, graph)

    def test_specialization_follows_origin(self):
        graph = check_calls.dependencies({1: dict(function="caller", calls=[dict(root=8), dict(root=2)]),
                                         2: dict(function="callee", calls=[])}, {8: 2})
        self.assertEqual(graph, {"caller": ["callee"], "callee": []})

    def test_shared_directories_contracts_and_plan_edits(self):
        rows = [dict(function="a", proofs="shared"), dict(function="b", proofs="shared"),
                dict(function="c", contracts="conditions.json", auto=True)]
        paths = {"examples/shared": "family", "examples/conditions.json": "conditions"}
        before = ci.fingerprints(rows, paths)
        graph = dict.fromkeys(before, [])
        for path, unchanged in [("examples/shared", {"c"}), ("examples/conditions.json", {"a", "b"})]:
            after = ci.fingerprints(rows, paths | {path: "new"})
            self.assertEqual(ci.unaffected(before, after, graph), unchanged)
        rows[0]["module"] = "elsewhere.goose"
        self.assertEqual(ci.unaffected(before, ci.fingerprints(rows, paths), graph), {"b", "c"})
        for path in ["../untracked", "/tmp/file", "missing"]:
            with self.assertRaises(ValueError):
                ci.fingerprints([dict(function="a", proofs=path)], paths)

    def test_new_function_and_optional_file_in_real_git_trees(self):
        with tempfile.TemporaryDirectory() as work, patch.object(ci, "ROOT", Path(work)):
            def commit():
                ci.git("add", ".")
                ci.git("-c", "user.name=Test", "-c", "user.email=test@example.org",
                       "commit", "-qm", "fixture", "--no-gpg-sign")

            ci.git("init", "-q")
            family = ci.ROOT / "examples/family"
            family.mkdir(parents=True)
            (family / "PROOF.bend").write_text("one")
            plan = ci.ROOT / ci.PLAN
            rows = [dict(function="a", proofs="family"), dict(function="b", auto=True)]
            plan.write_text(json.dumps(rows))
            commit()
            before = ci.snapshot("HEAD")
            (family / "BINDINGS.bend").write_text("two")
            rows.append(dict(function="c", auto=True))
            plan.write_text(json.dumps(rows))
            commit()
            after = ci.snapshot("HEAD")
            self.assertEqual(ci.unaffected(before, after, {"a": [], "b": [], "c": []}), {"b"})
            (family / "link").symlink_to("PROOF.bend")
            commit()
            with self.assertRaises(ValueError):
                ci.snapshot("HEAD")

    def test_global_changes_and_non_pr_runs_never_consult_github(self):
        for path in ["gooxedo", "src/main.goose", "trusted/kernel.py", "tests/check.py",
                     ".github/workflows/proofs.yml", "proof_search.py", "unexpected"]:
            self.assertFalse(ci.local_input(path))
        env = dict(BASE="base", GITHUB_BASE_REF="main", GITHUB_EVENT_NAME="pull_request")
        with patch.object(ci, "baseline") as find, patch.object(ci, "git", return_value=b"tools/ci_memo.py\0"):
            ci.discover(env)
            for event in ["push", "schedule", "workflow_dispatch"]:
                ci.discover(dict(env, GITHUB_EVENT_NAME=event))
            find.assert_not_called()

    def test_tests_and_documents_select_their_checks(self):
        for path, expected in [("tests/after_walk.py", True), ("docs/contracts.md", True), ("README.md", True),
                               ("tests/ci_gate.py", False), ("tests/ci_regression.py", False),
                               ("examples/compiler.json", False), ("docs/compiler-migration.csv", False)]:
            self.assertEqual(ci.test_input(path), expected)
        env = dict(BASE="base", GITHUB_BASE_REF="main", GITHUB_EVENT_NAME="pull_request", GITHUB_REPOSITORY="owner/repo")
        chosen = dict(compiler=False, regression=["regression-core"], examples=["a"])
        nothing = dict(compiler=False, regression=[], examples=[])
        for changed, source, expected in [
                ([b"tests/one.py", b"README.md"], (8, 2), chosen), ([b"README.md"], (8, 2), nothing),
                ([b"tests/one.py"], None, None), ([b"tests/one.py", b"proof_loops.py"], (8, 2), None),
                ([b"tests/one.py", b"tests/ci_gate.py"], (8, 2), None)]:
            with (self.subTest(changed=changed, source=source), tempfile.TemporaryDirectory() as work,
                  patch.object(ci, "git", return_value=b"\0".join(changed) + b"\0"),
                  patch.object(ci.ci_affected, "at"), patch.object(ci.ci_affected, "plan"),
                  patch.object(ci.ci_affected, "select", return_value=chosen),
                  patch.object(ci, "verified", return_value=source)):
                output = Path(work) / "outputs"
                output.touch()
                ci.discover(dict(env, GITHUB_OUTPUT=str(output)))
                found = output.read_text()
                self.assertEqual(json.loads(found.partition("=")[2]) if found else None, expected)


class Baseline(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(ci, "report"))

    def test_merged_pr_supplies_an_exact_tree_when_the_push_skipped(self):
        def get(path):
            if "workflows/" in path:
                return dict(workflow_runs=[])
            self.assertTrue(path.endswith("actions/runs/50"))
            return dict(status="completed", conclusion="success", run_attempt=3)

        with patch.object(ci.ci_proven, "find", return_value=50) as find:
            self.assertEqual(ci.baseline(get, "owner/repo", "base", "parent", "tree"), (50, 3))
            find.assert_called_once_with(get, "owner/repo", "parent", "base", "tree")

    def test_emits_only_unchanged_functions_for_the_exact_run(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "dependencies.json").write_text(json.dumps({"a": ["b"], "b": [], "c": []}))
            env = dict(BASE="base", GITHUB_EVENT_NAME="pull_request", GITHUB_BASE_REF="main",
                       RUNNER_TEMP=work, GITHUB_REPOSITORY="owner/repo", GITHUB_OUTPUT=str(root / "outputs"))
            with (patch.object(ci, "git", side_effect=[b"examples/compiler.json\0", b"parent", b"tree"]),
                  patch.object(ci, "snapshot", side_effect=[dict(a=0, b=1, c=0), dict(a=0, b=2, c=0)]),
                  patch.object(ci, "baseline", return_value=(8, 2)),
                  patch.object(ci_compiler, "plan", return_value={"compiler-1": ["a", "b"], "compiler-2": ["c"]}),
                  patch.object(ci_compiler, "examples", return_value=[["a", "b"], ["c"]])):
                ci.discover(env)
            outputs = dict(row.split("=", 1) for row in (root / "outputs").read_text().splitlines())
            self.assertEqual(json.loads(outputs["same"]), ["c"])
            self.assertEqual(json.loads(outputs["whole"]), ["compiler-2", "regression-examples-2"])
            self.assertEqual((outputs["run"], outputs["attempt"]), ("8", "2"))

    def test_requires_exact_successful_main_attempt(self):
        run = dict(id=45, run_attempt=2, head_sha="base", head_branch="main", path=ci.ci_proven.WORKFLOW,
                   head_repository=dict(full_name="owner/repo"), event="push", status="completed", conclusion="success")

        def get(path):
            if "/jobs?" in path:
                self.assertIn("45/attempts/2/", path)
                return {"jobs": [dict(name="Compiler", conclusion=outcome)]}
            return {"workflow_runs": [run | change]}

        def find():
            return ci.baseline(get, "owner/repo", "base", "parent", "tree")

        change, outcome = {}, "success"
        self.assertEqual(find(), (45, 2))
        with patch.object(ci.ci_proven, "find", return_value=None):
            for change in [dict(head_sha="other"), dict(head_branch="topic"), dict(conclusion="failure"),
                           dict(event="pull_request"), dict(path="other.yml")]:
                self.assertIsNone(find())
            change, outcome = {}, "skipped"
            self.assertIsNone(find())

    def test_missed_download_or_invalid_base(self):
        with tempfile.TemporaryDirectory() as work, patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request",
                CI_BASE_DOWNLOAD="failure", CI_BASE_PREFIX="7-1-", CI_UNCHANGED='["one"]', RUNNER_TEMP=work, BASE="base"):
            self.assertIsNone(ci.previous("compiler-1", "a" * 64))
            os.environ["CI_BASE_DOWNLOAD"] = "success"
            target = Path(work) / "base-shard/7-1-compiler-1"
            target.mkdir(parents=True)
            binding = dict(attempt="7-1-", shard="compiler-1", tree="tree", toolchain="a" * 64,
                           plan=digest(b"plan"), assignment=["one"])
            with patch.object(ci, "git", side_effect=lambda op, *args: {"show": b"plan", "rev-parse": b"tree",
                                                                        "status": b""}[op]):
                for change in [{}, dict(tree="other"), dict(shard="compiler-2"), dict(attempt="7-2-"),
                               dict(toolchain="b" * 64), dict(plan="bad")]:
                    (target / "result.json").write_text(json.dumps(dict(binding=binding | change, result={})))
                    if change:
                        with self.assertRaises(ValueError):
                            ci.previous("compiler-1", "a" * 64)
                    else:
                        self.assertEqual(ci.previous("compiler-1", "a" * 64)[-1], {"one"})


class MixedShard(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.object(ci, "report"))
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.old = self.work / "base"
        self.old.mkdir()
        self.output = self.work / "out"
        self.output.mkdir()
        self.names = ["changed", "same"]
        self.wasm = b"wasm"
        flags = ["--library", "-O2", *modulecheck.hosted_flags(modulecheck.SELFHOST_PAGES), "--check", "--dump-ir"]
        self.identity = dict(wasm_sha256=digest(self.wasm), flags=flags)
        self.previous = (self.old, self.names, self.prove(self.names, self.old / "members"), {"same"})
        self.enterContext(patch.object(ci, "previous", return_value=self.previous))

    def prove(self, names, output):
        # Exercise the actual transfer format. Use distinct bytes for the
        # carried and newly made proofs to catch a stale or extra blob.
        module = output.parent / "module"
        module.mkdir()
        (module / ci_members.WASM).write_bytes(self.wasm)
        entries = []
        for name in names:
            root = self.names.index(name)
            folder = module / f"function-{root}"
            folder.mkdir()
            files = {f: f.encode() for f in ci_members.REQUIRED}
            files.update({"Module.wasm": self.wasm, "capture.json": json.dumps(dict(root=root)).encode(),
                          "Proof.bendtt": f"{output.parent.name}-{name}".encode()})
            for f, data in files.items():
                (folder / f).write_bytes(data)
            receipt = dict(format=8, verdict=VERDICT, function=name, wasm={},
                           artifacts_sha256={f: digest(data) for f, data in files.items()})
            raw = json.dumps(receipt).encode()
            (folder / "receipt.json").write_bytes(raw)
            entries.append(dict(function=name, root=root, receipt_sha256=digest(raw)))
        ci_members.pack(module, dict(functions=entries, **self.identity), output)
        return dict(entries=entries, identity=self.identity,
                    reproduced={row["function"]: row["receipt_sha256"] for row in entries})

    def run_shard(self):
        return ci_gate.incremental("compiler", "compiler-1", dict(assignment=self.names, toolchain="a" * 64), self.output)

    def test_mixed_transfer_restores_exact_inventory(self):
        with patch.object(ci_compiler, "prove", side_effect=self.prove) as prove:
            result = self.run_shard()
            prove.assert_called_once_with(["changed"], self.output / "members")
        (self.work / ci_members.WASM).write_bytes(self.wasm)
        ci_members.restore(self.output / "members", self.work, result["entries"])
        self.assertEqual((self.work / "function-0/Proof.bendtt").read_bytes(), b"out-changed")
        self.assertEqual((self.work / "function-1/Proof.bendtt").read_bytes(), b"base-same")

    def test_no_empty_batch(self):
        self.previous[-1].update(self.names)
        with patch.object(ci_compiler, "prove") as prove:
            ci_compiler.validate(self.names, self.run_shard())
            prove.assert_not_called()

    def test_corruption_rechecks_everything(self):
        (self.old / "members" / digest(b"base-same")).write_bytes(b"damaged")
        with patch.object(ci_compiler, "prove", side_effect=self.prove) as prove:
            self.run_shard()
            prove.assert_called_once_with(self.names, self.output / "members")

    def test_fresh_failure_is_fatal(self):
        with patch.object(ci_compiler, "prove", side_effect=ValueError("rejected")) as prove:
            with self.assertRaisesRegex(ValueError, "rejected"):
                self.run_shard()
            self.assertEqual(prove.call_count, 1)


if __name__ == "__main__":
    unittest.main()
