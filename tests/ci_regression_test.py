"""Exercise only regression scheduling and reporting, without generating proof results."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import ci_regression as ci
from ci_regression import check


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

    def test_exact_partition(self):
        names = [r["function"] for r in json.loads(check.COMPILER_PLAN.read_bytes())]
        self.assertCountEqual(names, [name for group in self.examples for name in group["roots"]])
        for group in self.examples:
            roots = group["roots"]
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
