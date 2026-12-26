"""Exercise only regression scheduling and reporting, without generating proof results."""

import json
import multiprocessing
import os
from pathlib import Path
import re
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
        # Workers are forked, so they report through a file and shared locks.
        owner = os.getpid()
        start = multiprocessing.Barrier(2, timeout=10)
        release = multiprocessing.Event()

        def runtime(name, folder):
            self.assertEqual(folder, Path(name))
            if name in ("first", "second"):
                start.wait()
            if name == "first":
                self.assertTrue(release.wait(10))
            with open(log, "ab", buffering=0) as stream:
                stream.write(f"{os.getpid()} {name}\n".encode())
            if name == "second":
                release.set()

        def finished():
            return [line.split()[1] for line in log.read_text().splitlines()]

        def followup(work, folder):
            self.assertEqual(os.getpid(), owner)
            self.assertCountEqual(finished(), self.names)

        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "log"
            done = self.examples(2, runtime, cases=(("second", followup), ("first", followup)))
            workers = {line.split()[0] for line in log.read_text().splitlines()}
            self.assertEqual(len(workers), 2)
            self.assertNotIn(str(owner), workers)
            self.assertLess(finished().index("second"), finished().index("first"))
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


class AgreementChecks(unittest.TestCase):
    def test_partial_proofs_and_their_callees_run_once(self):
        requests = json.loads((check.ROOT / "examples/agreed.json").read_bytes())
        reported = json.loads((check.ROOT / "examples/reported.json").read_bytes())
        names = [row["function"] for row in [*requests, *reported]]
        full = json.loads(check.COMPILER_PLAN.read_bytes())
        by_name = {r["function"]: r for r in [*requests, *reported, *full]}
        linked = {name for name in names if "known" in by_name[name]}
        while True:
            deps = {dep.lstrip("+") for name in linked for dep in by_name[name].get("known", ())}
            if deps <= linked:
                break
            linked |= deps
        groups = [check.agreed_direct, check.agreed_calls, check.agreed_reports]
        self.assertEqual(len({name for name, fns in ci.GROUPS.items() if set(fns) & set(groups)}), 3)
        plans = []

        def batch(source, plan, *, options, jobs):
            self.assertEqual(options, ["--check-known"])
            rows = json.loads(plan.read_bytes())
            plans.append((rows, jobs))
            folders = {}
            for row in rows:
                name = row["function"]
                folder = folders[name] = plan.parent / name
                folder.mkdir()  # a second batch cannot silently repeat a function
                receipt = {"wasm": {}}
                if name in names:
                    receipt["partial"] = True
                if "assumes" in row:
                    receipt["assumes"] = row["assumes"].split(",")
                (folder / "receipt.json").write_text(json.dumps(receipt))
            return folders

        with (tempfile.TemporaryDirectory() as tmp,
              patch.object(check, "SELFHOST", Path(tmp), create=True),
              patch.object(check, "batch", batch), patch.object(check, "run") as run,
              patch.object(check, "print", create=True),
              patch("known_calls.writers", return_value=(1, 1)) as writers):
            for group in groups:
                group(Path(tmp))
            writers.assert_called_once_with(Path(tmp) / "cc_run_skip", Path(tmp) / "cc_number", Path(tmp))
            self.assertCountEqual([c.args[-1].name for c in run.call_args_list], names)
        self.assertEqual([jobs for _, jobs in plans], [None, 2, None])
        self.assertEqual(plans[0][0], [r for r in requests if r["function"] not in linked])
        self.assertEqual(plans[2][0], [r for r in reported if r["function"] not in linked])
        self.assertCountEqual([row["function"] for row in plans[1][0]], linked)

    def test_empty_batch_when_all_reports_are_linked(self):
        with patch.object(check, "batch") as batch:
            self.assertEqual(check.agreement_batch(None, []), {})
            batch.assert_not_called()

    def test_partial_and_full_dependencies_stay_with_their_callers(self):
        requests = [{"function": "solo"}, {"function": "leaf"}, {"function": "mid", "known": ["+first"]},
                    {"function": "outer", "known": ["mid", "report"]}]
        reports = [{"function": "direct", "assumes": "fail"}, {"function": "report", "assumes": "warn"}]
        full = [{"function": "first", "known": ["leaf", "last"]},
                {"function": "last", "proofs": "writer", "contracts": "claim.json"}]
        with patch.object(Path, "read_text", side_effect=list(map(json.dumps, [requests, reports, full]))):
            direct, linked, support, other = check.agreement_plans()
        self.assertEqual(direct, requests[:1])
        self.assertEqual(linked, [*requests[1:], reports[1]])
        self.assertEqual(other, reports[:1])
        self.assertEqual(support, [full[0], {"function": "last", "proofs": str(check.ROOT / "examples/writer"),
                                             "contracts": str(check.ROOT / "examples/claim.json")}])

    def test_reject_duplicate_and_full_entries(self):
        full = json.loads(check.COMPILER_PLAN.read_bytes())[0]
        with patch.object(Path, "read_text", side_effect=['[{"function":"f"}]', '[{"function":"f"}]']):
            with self.assertRaisesRegex(AssertionError, "duplicate partial"):
                check.agreement_plans()
        with patch.object(Path, "read_text", side_effect=["[]", '[{"function":"broken"}]']):
            with self.assertRaisesRegex(AssertionError, "missing error reports"):
                check.agreement_plans()
        with patch.object(Path, "read_text", side_effect=[json.dumps([full]), "[]", json.dumps([full])]):
            with self.assertRaisesRegex(AssertionError, "proved in full"):
                check.agreement_plans()

    def test_partial_status_and_assumptions_are_still_checked(self):
        requests = [{"function": "report", "assumes": "diagnose"}]
        with (tempfile.TemporaryDirectory() as tmp,
              patch.object(check, "SELFHOST", Path(tmp), create=True),
              patch.object(check, "agreement_plans", return_value=([], [], [], requests)),
              patch.object(check, "batch", return_value={"report": Path(tmp)}),
              patch.object(check, "run")):
            for record, message in (
                ({"wasm": {}}, "partial proof"),
                ({"partial": True, "wasm": {"static_views": [1]}, "assumptions": []}, "static bytes"),
                ({"partial": True, "wasm": {}, "assumes": []}, "error reports"),
            ):
                (Path(tmp) / "receipt.json").write_text(json.dumps(record))
                with self.assertRaisesRegex(AssertionError, message):
                    check.agreed_reports(Path(tmp))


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

    def test_incremental_examples_keep_their_negative_checks(self):
        old = next(group for group in self.examples if "different_comparison:lex_digit" in group["work"])
        shard = old["shard"]
        expected = ci.plan()[shard]
        retained = set(expected["roots"]) - {"lex_digit"}
        saved = ci.inherited(shard, expected, (None, expected, old, retained))
        done = [case for case in old["work"] if case.endswith(":lex_digit")]
        with (tempfile.TemporaryDirectory() as work, patch.dict(os.environ, GOOSEW="fixture", SELFHOST=work),
              patch.object(check, "configure"), patch.object(check, "SELFHOST", Path(work), create=True),
              patch.object(ci, "identity", return_value=old["identity"]),
              patch.object(check, "compiler_examples", return_value=({"lex_digit": None}, done)) as run):
            (Path(work) / "main.goose").touch()
            self.assertEqual(ci.run(shard, saved), old)
            self.assertEqual(run.call_args.args[1], ["lex_digit"])
            run.return_value = ({"lex_digit": None}, done[:-1])
            with self.assertRaisesRegex(ValueError, "incomplete"):
                ci.run(shard, saved)
            run.reset_mock()
            all_saved = ci.inherited(shard, expected, (None, expected, old, set(expected["roots"])))
            self.assertEqual(ci.run(shard, all_saved), old)
            run.assert_not_called()

    def test_missing_base_negative_forces_fresh_work(self):
        group = next(group for group in self.examples if "different_comparison:lex_digit" in group["work"])
        expected = ci.plan()[group["shard"]]
        group["work"].remove("different_comparison:lex_digit")
        partial = {field: group[field] for field in ("work", "roots")}
        self.assertIsNone(ci.inherited(group["shard"], expected, (None, partial, group, {"lex_digit"})))

    def test_exact_partition(self):
        names = [r["function"] for r in json.loads(check.COMPILER_PLAN.read_bytes())]
        self.assertCountEqual(names, [name for group in self.examples for name in group["roots"]])
        for group in self.examples:
            roots = group["roots"]
            expected = [f"compiler_runtime:{name}" for name in roots]
            expected += [f"{fn.__name__}:{name}" for name, fn, *_ in check.COMPILER_CASES if name in roots]
            self.assertEqual(group["work"], expected)
        self.assertEqual(ci.validate(reversed(self.results)), self.examples[0]["identity"])

    def test_every_planned_function_has_a_runtime_test(self):
        # Without one, its shard fails only after all of its proofs. The hints
        # in ci_regression.py also name functions, but they are no tests.
        folder = Path(check.__file__).parent
        sources = [path for path in folder.iterdir()
                   if path.suffix in (".py", ".mjs") and not path.name.startswith("ci_")]
        named = set(re.findall(r"\w+", "\n".join(path.read_text() for path in sources)))
        # tests/wasm.mjs selects these by a pattern.
        pattern = re.compile("guide_section_[a-z]+|cache_put_u(32|64)")
        names = [r["function"] for r in json.loads(check.COMPILER_PLAN.read_bytes())]
        self.assertEqual([name for name in names if name not in named and not pattern.fullmatch(name)], [])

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
