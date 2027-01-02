"""Exercise only regression scheduling and reporting, without generating proof results."""

import io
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
from tools import ci_agreed


class PartialProofs(unittest.TestCase):
    def setUp(self):
        self.agreed, self.reported = [json.loads((check.ROOT / "examples" / name).read_text())
                                      for name in ("agreed.json", "reported.json")]
        self.compiler = {r["function"]: r for r in json.loads(check.COMPILER_PLAN.read_text())}

    def owners(self, requests):
        parts = check.agreed_parts(requests, self.compiler)
        self.assertCountEqual([n for part in parts for n in part], [r["function"] for r in requests])
        return {name: i for i, part in enumerate(parts) for name in part}

    def test_append_to_either_file_and_reorder(self):
        # The end of agreed.json is in the middle of the combined list.
        for extra in ([], [{"function": "unlisted"}, {"function": "also_unlisted"}]):
            agreed = self.agreed + extra
            before = self.owners(agreed + self.reported)
            for i in (0, len(agreed), len(before)):
                rows = agreed + self.reported
                rows.insert(i, {"function": "one_more"})
                after = self.owners(rows)
                after.pop("one_more")
                self.assertEqual(after, before)
            self.assertEqual(self.owners(list(reversed(agreed + self.reported))), before)

    # Use fixed hints for these small graphs. The real endpoints move
    # to the full plan as their entry conditions are proved.
    @patch.object(ci_agreed, "HOMES", (("left",), ("right",), ("other",)))
    def test_bridge_moves_only_one_endpoint(self):
        left, right = "left", "right"
        rows = self.agreed + [dict(function=n) for n in (left, right, "other")] + self.reported
        before = self.owners(rows)
        self.assertNotEqual(before[left], before[right])
        for known in ([left, right], ["+" + right, left]):
            bridge = {"function": "bridge", "known": known}
            after = self.owners([bridge, *rows])
            self.assertEqual(after["bridge"], after[left])
            self.assertEqual(after[left], after[right])
            moved = {name for name in before if before[name] != after[name]}
            self.assertIn(moved, ({left}, {right}))

    @patch.object(ci_agreed, "HOMES", (("left",), ("right", "peer"), ()))
    def test_majority_and_full_callee_chains(self):
        # A partial reachable via a full dependency also needs its own row
        # in the caller's job. A shared full-only dependency imposes no tie.
        rows = [dict(function="left", known=["+full"]),
                dict(function="right", known=["+peer"]),
                dict(function="peer", known=["right"])]
        self.compiler = {"full": dict(function="full", known=["+middle"]),
                         "middle": dict(function="middle", known=["full"])}
        before = self.owners(rows)
        self.assertNotEqual(before["left"], before["right"])
        rows[1]["known"].append("full")
        self.assertEqual(self.owners(rows), before)
        self.compiler["middle"]["known"].append("right")
        self.assertEqual(set(self.owners(rows).values()), {before["right"]})

    def test_unlisted_component_keeps_its_leaf(self):
        leaf = dict(function="unlisted_leaf")
        caller = dict(function="a_caller", known=["+unlisted_leaf"])
        outer = dict(function="another", known=["a_caller"])
        before = self.owners([leaf])
        after = self.owners([outer, caller, leaf])
        self.assertEqual(set(after.values()), {before["unlisted_leaf"]})
        self.assertEqual(self.owners([leaf, outer, caller]), after)
        other = self.owners([leaf, dict(function="separate"), caller, outer])
        self.assertEqual({k: other[k] for k in after}, after)

    def test_invalid_assignments(self):
        hints = [name for part in ci_agreed.HOMES for name in part]
        self.assertEqual(len(hints), len(set(hints)))
        with self.assertRaisesRegex(AssertionError, "listed twice"):
            self.owners([*self.agreed, *self.reported, self.agreed[0]])
        with self.assertRaisesRegex(AssertionError, "proved in full"):
            self.owners([next(iter(self.compiler.values()))])

    def test_all_shards_dispatch_their_checks(self):
        own = {r["function"]: r for r in self.agreed + self.reported}
        executed = []
        dependencies = []

        def batch(source, plan, options):
            self.assertEqual(options, ["--check-known"])
            output = {}
            rows = json.loads(plan.read_text())
            names = {r["function"] for r in rows}
            for row in rows:
                name = row["function"]
                self.assertLessEqual({n.lstrip("+") for n in row.get("known", [])}, names)
                if name in own:
                    self.assertEqual(row, own[name])
                    executed.append(name)
                else:
                    self.assertIn(name, self.compiler)
                    dependencies.append(name)
                folder = work / name
                folder.mkdir()  # No later batch may repeat this proof.
                receipt = dict(partial=row.get("partial"), wasm={}, assumes=row.get("assumes", "").split(","))
                (folder / "receipt.json").write_text(json.dumps(receipt))
                output[name] = folder
            return output

        with (tempfile.TemporaryDirectory() as tmp, patch.object(check, "SELFHOST", Path(tmp), create=True),
              patch.object(check, "batch", batch), patch.object(check, "run") as node,
              patch("read_rehash.check") as rehash, patch("list_rehash.check") as rebuild,
              patch("format_hooks.check") as hooks,
              patch("counting_rows.check") as counted, patch("fresh_remove.check") as fresh,
              patch("known_calls.writers") as forged, patch.object(check, "print", create=True)):
            work = Path(tmp)
            for i in range(check.AGREED_PARTS):
                ci.GROUPS[f"regression-agreed-{i + 1}"][0](work)
            self.assertCountEqual(executed, list(own))
            # Compute the expected closure independently of the scheduler.
            by_name = {**self.compiler, **own}
            expected = set(own)
            pending = list(own)
            while pending:
                new = {n.lstrip("+") for n in by_name[pending.pop()].get("known", ())} - expected
                pending.extend(new)
                expected.update(new)
            self.assertCountEqual(dependencies, expected - own.keys())
            rehash.assert_not_called()
            rebuild.assert_not_called()
            hooks.assert_not_called()
            counted.assert_not_called()
            fresh.assert_not_called()
            self.assertCountEqual([call.args for call in node.call_args_list],
                                  [("node", check.ROOT / "tests/wasm.mjs", work / name) for name in own])
            forged.assert_not_called()

    def test_format_hooks_use_full_plan(self):
        name = "check_has_format_hooks"
        row = self.compiler[name]
        self.assertTrue(row["auto"] and row["contracts"])
        self.assertNotIn("partial", row)
        folder = Path(name)
        with patch("format_hooks.check") as hooks, patch.object(check, "run") as node:
            check.compiler_runtime(name, folder)
            hooks.assert_called_once_with(folder)
            node.assert_called_once_with("node", check.ROOT / "tests/wasm.mjs", folder)

    def test_counting_rows_use_full_plan(self):
        for name in ("check_binding_at", "check_interval_at"):
            with (self.subTest(name=name), patch("counting_rows.check") as counted,
                  patch.object(check, "run") as node):
                row = self.compiler[name]
                self.assertTrue(row["general"] and row["auto"] and row["contracts"])
                self.assertNotIn("partial", row)
                folder = Path(name)
                check.compiler_runtime(name, folder)
                counted.assert_called_once_with(folder)
                node.assert_called_once_with("node", check.ROOT / "tests/wasm.mjs", folder)

    def test_rehash_uses_full_plan(self):
        cases = [("life_reads_rehash", "read_rehash.check"),
                 ("life_list_rehash", "list_rehash.check"),
                 ("life_summary_reserve", "list_rehash.check"),
                 ("life_span_rehash", "list_rehash.check"),
                 ("life_typed_rehash", "list_rehash.check")]
        for name, function in cases:
            with self.subTest(name=name), patch(function) as rebuilt, patch.object(check, "run") as node:
                row = self.compiler[name]
                self.assertTrue(row["proofs"] and row["contracts"])
                self.assertNotIn("partial", row)
                folder = Path(name)
                check.compiler_runtime(name, folder)
                rebuilt.assert_called_once_with(folder)
                node.assert_called_once_with("node", check.ROOT / "tests/wasm.mjs", folder)

    def test_compaction_uses_full_plan(self):
        name = "lin_fresh_remove"
        row = self.compiler[name]
        self.assertTrue(row["proofs"] and row["contracts"])
        self.assertNotIn("partial", row)
        folder = Path(name)
        with patch("fresh_remove.check") as fresh, patch.object(check, "run") as node:
            check.compiler_runtime(name, folder)
            fresh.assert_called_once_with(folder)
            node.assert_called_once_with("node", check.ROOT / "tests/wasm.mjs", folder)

    def test_nearest_frames_use_full_plan(self):
        for name in ("life_nearest_recursive", "life_nearest_recursive_slow"):
            with self.subTest(name=name), patch("nearest_frames.check") as frames, patch.object(check, "run") as node:
                row = self.compiler[name]
                self.assertTrue(row["proofs"] and row["contracts"])
                self.assertNotIn("partial", row)
                folder = Path(name)
                check.compiler_runtime(name, folder)
                frames.assert_called_once_with(folder)
                node.assert_called_once_with("node", check.ROOT / "tests/wasm.mjs", folder)

    def test_writer_pair_uses_assembled_members(self):
        import compiler
        archive = {"functions": [{"function": "cc_number", "root": 3},
                                 {"function": "cc_run_skip", "root": 7}]}
        with patch("known_calls.writers") as forged:
            compiler.writer_pair(Path("joined"), archive)
        forged.assert_called_once()
        self.assertEqual(forged.call_args.args[:2], (Path("joined/function-7"), Path("joined/function-3")))

    def test_batch_forwards_proof_timings_but_not_other_output(self):
        timing = "case-ns bend proof:fixture 123\ntree-kb bendtt:fixture 345\ncase-ns bendtt proof:fixture 456"
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            plan = folder / "plan.json"
            plan.write_text(json.dumps([dict(function="fixture")]))
            receipt = folder / "receipt.json"
            receipt.write_text(json.dumps(dict(params=None, ir_sha256="ir", artifacts_sha256={"Module.wasm": "wasm"})))
            stderr = f"{timing}\ncase-ns bendtt other:fixture 1\nother output\n"
            result = subprocess.CompletedProcess([], 0, f"{receipt}\n", stderr)
            with (patch.object(subprocess, "run", return_value=result),
                  patch.object(check, "checked_folder", return_value=folder),
                  patch.object(sys, "stderr", new_callable=io.StringIO) as log):
                check.batch(folder / "main.goose", plan)
                self.assertEqual(log.getvalue(), timing + "\n")

    def test_parts(self):
        requests = self.agreed + self.reported
        parts = check.agreed_parts(requests, self.compiler)
        self.assertEqual(len(parts), check.AGREED_PARTS)
        self.assertEqual(sum(ci.GROUPS[f"regression-agreed-{i + 1}"] == (getattr(check, f"agreed_{i + 1}"),)
                             for i in range(len(parts))), len(parts))
        self.assertCountEqual([name for part in parts for name in part], [r["function"] for r in requests])
        self.assertTrue(all(parts))

    def test_known_functions_have_their_own_entry(self):
        plans = [json.loads((check.ROOT / "examples" / f"{name}.json").read_text()) for name in ("compiler", "agreed", "reported")]
        general = {r["function"]: r.get("general", False) for plan in plans for r in plan}
        for request in [r for plan in plans for r in plan]:
            for name in request.get("known", ()):
                with self.subTest(caller=request["function"], callee=name):
                    # The "+" says that the callee's own proof reads its loops with the general rule.
                    self.assertEqual(general.get(name.lstrip("+")), name.startswith("+"))

    def test_callers_stay_with_their_callees(self):
        requests = [{"function": name} for name in "abcdef"]
        requests[1]["known"] = ["+e"]
        requests[5]["known"] = ["b", "elsewhere"]
        parts = check.agreed_parts(requests, {"elsewhere": {"function": "elsewhere"}})
        self.assertIn({"b", "e", "f"}, [part & {"b", "e", "f"} for part in parts])
        self.assertCountEqual([name for part in parts for name in part], "abcdef")

    def test_missing_dependency_is_not_dropped(self):
        with self.assertRaisesRegex(KeyError, "missing"):
            check.agreed_parts([{"function": "one", "known": ["+missing"]}], {})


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
