"""Exercise only regression scheduling and reporting, without generating proof results."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

import ci_regression as ci
from ci_regression import check


class ExampleRuntime(unittest.TestCase):
    names = ["first", "second", "third"]

    def examples(self, jobs, runtime, *, subset=True, cases=()):
        folders = {name: Path(name) for name in self.names}
        with (patch.dict(os.environ, GOOXEDO_JOBS=str(jobs)),
              patch.object(check, "SELFHOST", Path("fixture"), create=True),
              patch.object(check, "batch", return_value=folders),
              patch.object(check, "compiler_runtime", runtime),
              patch.object(check, "COMPILER_CASES", cases),
              patch.object(check, "print", create=True)):
            _, done = check.compiler_examples(Path("work"), self.names if subset else None)
            return done

    def test_bounded_overlap_and_ordered_followups(self):
        owner = threading.current_thread()
        start = threading.Barrier(2, timeout=10)
        release = threading.Event()
        finished = []
        workers = set()

        def runtime(name, folder):
            self.assertEqual(folder, Path(name))
            workers.add(threading.current_thread())
            if name in ("first", "second"):
                start.wait()
            if name == "first":
                self.assertTrue(release.wait(10))
            finished.append(name)
            if name == "second":
                release.set()

        def followup(work, folder):
            self.assertIs(threading.current_thread(), owner)
            self.assertCountEqual(finished, self.names)

        done = self.examples(8, runtime, cases=(("second", followup), ("first", followup)))
        self.assertEqual(len(workers), 2)
        self.assertLess(finished.index("second"), finished.index("first"))
        self.assertEqual(done, ["compiler_runtime:first", "compiler_runtime:second", "compiler_runtime:third",
                                "followup:second", "followup:first"])

    def test_default_and_one_worker_stay_serial(self):
        for jobs, subset in [(3, False), (1, True)]:
            calls = []
            self.examples(jobs, lambda name, _: calls.append((name, threading.current_thread())), subset=subset)
            self.assertEqual(calls, [(name, threading.current_thread()) for name in self.names])

    def test_worker_failure_stops_followups(self):
        def runtime(name, folder):
            if name == "second":
                raise AssertionError("runtime fixture failed")

        def followup(work, folder):
            self.fail("ran negative after a failed runtime")

        with self.assertRaisesRegex(AssertionError, "runtime fixture failed"):
            self.examples(2, runtime, cases=(("first", followup),))

    def test_subset_timing_uses_full_positions_and_keeps_rejections(self):
        names = [r["function"] for r in json.loads(check.COMPILER_PLAN.read_bytes())]
        name = names[-1]

        def fail(work, folder):
            raise AssertionError("unchanged rejection")

        with tempfile.TemporaryDirectory() as directory:
            data = Path(directory) / "times"
            cases = ((names[0], fail), (name, fail))
            with (patch.dict(os.environ, GOOXEDO_TIMING=str(data), GOOXEDO_JOBS="1"),
                  patch.object(check, "SELFHOST", Path("fixture"), create=True),
                  patch.object(check, "batch", return_value={name: Path(directory)}),
                  patch.object(check, "compiler_runtime"), patch.object(check, "COMPILER_CASES", cases),
                  patch("os.write") as emit,
                  self.assertRaisesRegex(AssertionError, "unchanged rejection")):
                check.compiler_examples(Path(directory), [name])
            self.assertEqual([call.args[1].decode().split()[:3] for call in emit.call_args_list], [
                ["case-ns", "example-runtime", f"compiler_runtime:{name}"],
                ["case-ns", "example-negatives", f"fail:{name}"],
            ])
            labels = [line.split()[0] for line in data.read_text().splitlines()]
            index = len(names) - 1
            self.assertCountEqual(labels, [f"example-{index}-runtime", "example-runtime",
                                           f"example-{index}-followup-1", "example-negatives"])

    def test_arithmetic_arguments_and_timing_survive_a_failure(self):
        calls = []

        def word_operators():
            calls.append("word")

        def signed_math(work):
            calls.append(work)
            raise AssertionError("arithmetic fixture failed")

        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            data = work / "times"
            with (patch.dict(os.environ, GOOXEDO_TIMING=str(data)),
                  patch.object(check, "word_operators", word_operators),
                  patch.object(check, "ARITHMETIC_CHECKS", (word_operators, signed_math)),
                  patch("os.write") as emit):
                check.run_standard(word_operators, work)
                with self.assertRaisesRegex(AssertionError, "arithmetic fixture failed"):
                    check.run_standard(signed_math, work)
            self.assertEqual(calls, ["word", work])
            self.assertEqual([line.split()[0] for line in data.read_text().splitlines()], ["arithmetic"] * 2)
            self.assertEqual([call.args[1].decode().split()[:3] for call in emit.call_args_list], [
                ["case-ns", "arithmetic", "arithmetic_checks:word_operators"],
                ["case-ns", "arithmetic", "arithmetic_checks:signed_math"],
            ])


class RegressionPlan(unittest.TestCase):
    def setUp(self):
        self.results = []
        for shard, expected in ci.plan().items():
            result = {"shard": shard, **expected}
            if expected["roots"]:
                sha = "0" * 64
                result["identity"] = dict(flags=ci.FLAGS.copy(), ir_sha256=sha, wasm_sha256=sha,
                                          sources_sha256={"fixture": sha}, extractor_sha256=sha,
                                          goosew=dict(version="fixture", sha256=sha),
                                          bend=dict(version="fixture", sha256=sha), bendtt=dict(sha256=sha))
            self.results.append(result)
        self.examples = [result for result in self.results if result["roots"]]

    def test_weighted_groups(self):
        # Tied heavy roots are deliberately out of alphabetical order. Total
        # weight is eight in every bin, with ties going to the first bin.
        weights = {"a": 1, "z": 5, "m": 3, "y": 5, "n": 3, "h": 4, "b": 1, "c": 1, "d": 1}
        expected = [["z", "n"], ["a", "y", "b", "c"], ["m", "h", "d"]]
        with patch.object(ci, "example_cost", weights.__getitem__):
            for _ in range(2):
                self.assertEqual(ci.example_groups(list(weights), 3), expected)

    def test_new_example_keeps_its_checks(self):
        requests = json.loads(check.COMPILER_PLAN.read_bytes())
        requests.append({"function": "new_fixture"})
        with (patch.object(check, "COMPILER_PLAN") as plan,
              patch.object(check, "COMPILER_CASES", (*check.COMPILER_CASES, ("new_fixture", check.final_checks)))):
            plan.read_bytes.return_value = json.dumps(requests).encode()
            owner, = [group for group in ci.plan().values() if "new_fixture" in group["roots"]]
        self.assertIn("compiler_runtime:new_fixture", owner["work"])
        self.assertIn("final_checks:new_fixture", owner["work"])

    def test_serial_checks_partitioned_once(self):
        serial = (*check.STANDARD_CHECKS, *check.SELFHOST_CHECKS, check.final_checks)
        groups = [result["work"] for result in self.results if not result["roots"]]
        self.assertCountEqual([name for group in groups for name in group], [fn.__name__ for fn in serial])
        arithmetic = check.ARITHMETIC_CHECKS
        self.assertEqual(arithmetic, (
            check.word_operators, check.signed_math, check.signed_products, check.signed_division,
            check.unsigned_division, check.decimal_digits, check.bitmap_scans, check.local_updates,
            check.signed_index, check.automatic_conditions,
        ))
        start = check.STANDARD_CHECKS.index(arithmetic[0])
        self.assertEqual(check.STANDARD_CHECKS[start:start + len(arithmetic)], arithmetic)
        names = {fn.__name__ for fn in arithmetic}
        self.assertGreater(sum(not names.isdisjoint(group) for group in groups), 1)

    def test_exact_partition(self):
        names = [r["function"] for r in json.loads(check.COMPILER_PLAN.read_bytes())]
        self.assertGreaterEqual(len(names), 402)
        self.assertEqual(len(self.examples), ci.EXAMPLE_SHARDS)
        self.assertCountEqual(names, [name for group in self.examples for name in group["roots"]])
        self.assertEqual([group["roots"] for group in self.examples], ci.example_groups(names, ci.EXAMPLE_SHARDS))
        for group in self.examples:
            roots = group["roots"]
            self.assertEqual(roots, [name for name in names if name in roots])
            expected = [f"compiler_runtime:{name}" for name in roots]
            expected += [f"{fn.__name__}:{name}" for name, fn, *_ in check.COMPILER_CASES if name in roots]
            self.assertEqual(group["work"], expected)
        self.assertEqual(ci.validate(reversed(self.results)), self.examples[0]["identity"])

    def test_missing_or_duplicate_shard(self):
        with self.assertRaises(ValueError):
            ci.validate(self.results[1:])
        with self.assertRaises(ValueError):
            ci.validate([*self.results, self.examples[0]])

    def test_missing_negative(self):
        case = "different_comparison:lex_digit"
        group, = [result for result in self.examples if case in result["work"]]
        group["work"].remove(case)
        with self.assertRaises(ValueError):
            ci.validate(self.results)

    def test_changed_roots(self):
        self.examples[0]["roots"].reverse()
        with self.assertRaises(ValueError):
            ci.validate(self.results)

    def test_bad_assignments(self):
        standard = max((row for row in self.results if not row["roots"]), key=lambda row: len(row["work"]))
        for group, key in ((standard, "work"), (self.examples[0], "work"), (self.examples[0], "roots")):
            items = group[key]
            for changed in (items[1:], [*items, items[0]], items[1:] + items[:1]):
                with self.subTest(shard=group["shard"], key=key, count=len(changed)), self.assertRaises(ValueError):
                    ci.validate([row | {key: changed} if row is group else row for row in self.results])

    def test_split_compilation(self):
        self.examples[-1]["identity"]["wasm_sha256"] = "1" * 64
        with self.assertRaises(ValueError):
            ci.validate(self.results)

    def test_wrong_profile_even_on_all_shards(self):
        for result in self.examples:
            result["identity"]["flags"].append("--different")
        with self.assertRaises(ValueError):
            ci.validate(self.results)

    def test_failed_check_cannot_publish(self):
        def rejection(work, folder):
            raise AssertionError("failed negative fixture")

        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "result.json"
            shard = self.examples[0]
            args = ["ci_regression.py", shard["shard"], "--output", str(output)]
            env = dict(GOOSEW=sys.executable, SELFHOST=str(check.ROOT / "src"))
            with (patch.object(sys, "argv", args), patch.dict(os.environ, env),
                  patch.object(check, "COMPILER_CASES", ((shard["roots"][0], rejection),)),
                  patch.object(check, "batch", return_value=dict.fromkeys(shard["roots"])),
                  patch.object(check, "compiler_runtime")):
                with self.assertRaisesRegex(AssertionError, "failed negative fixture"):
                    ci.main()
            self.assertFalse(output.exists())

    def test_timing_keeps_rejection_checks_and_omits_arguments(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "timing"
            with (patch.dict(os.environ, GOOXEDO_TIMING=str(path)),
                  patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "", ""))):
                with self.assertRaisesRegex(AssertionError, "expected rejection"):
                    check.verify("source", "fixture", "proof", failure="expected diagnostic")
            self.assertRegex(path.read_text(), r"^expected-failure [0-9]+\n\Z")


if __name__ == "__main__":
    unittest.main()
