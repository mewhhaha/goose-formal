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

    def test_bridge_moves_only_one_endpoint(self):
        left, right = "lin_real_fn", "life_class_slot"
        before = self.owners(self.agreed + self.reported)
        self.assertNotEqual(before[left], before[right])
        for known in ([left, right], ["+" + right, left]):
            bridge = {"function": "bridge", "known": known}
            after = self.owners([*self.agreed, bridge, *self.reported])
            self.assertEqual(after["bridge"], after[left])
            self.assertEqual(after[left], after[right])
            moved = {name for name in before if before[name] != after[name]}
            self.assertIn(moved, ({left}, {right}))

    def test_majority_and_full_callee_chains(self):
        # A partial reachable via a full dependency also needs its own row
        # in the caller's job. A shared full-only dependency imposes no tie.
        rows = [dict(function="lin_real_fn", known=["+full"]),
                dict(function="life_class_slot", known=["+cc_has_capture"]),
                dict(function="cc_has_capture", known=["life_class_slot"])]
        self.compiler["full"] = dict(function="full", known=["+middle"])
        self.compiler["middle"] = dict(function="middle", known=["full"])
        before = self.owners(rows)
        self.assertNotEqual(before["lin_real_fn"], before["life_class_slot"])
        rows[1]["known"].append("full")
        self.assertEqual(self.owners(rows), before)
        self.compiler["middle"]["known"].append("life_class_slot")
        self.assertEqual(set(self.owners(rows).values()), {before["life_class_slot"]})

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
        from tools import ci_agreed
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
                folder.mkdir(exist_ok=True)
                receipt = dict(partial=row.get("partial"), wasm={}, assumes=row.get("assumes", "").split(","))
                (folder / "receipt.json").write_text(json.dumps(receipt))
                output[name] = folder
            return output

        with (tempfile.TemporaryDirectory() as tmp, patch.object(check, "SELFHOST", Path(tmp), create=True),
              patch.object(check, "batch", batch), patch.object(check, "run") as node,
              patch("known_calls.writers", return_value=(0, 0)) as forged, patch.object(check, "print", create=True)):
            work = Path(tmp)
            for i in range(check.AGREED_PARTS):
                ci.GROUPS[f"regression-agreed-{i + 1}"][0](work)
            self.assertCountEqual(executed, list(own))
            # The current hints keep each shared full proof in a single batch.
            from tools import ci_agreed
            self.assertCountEqual(dependencies, ci_agreed.callees(own.values(), self.compiler) - own.keys())
            self.assertCountEqual([call.args for call in node.call_args_list],
                                  [("node", check.ROOT / "tests/wasm.mjs", work / name) for name in own])
            forged.assert_called_once_with(work / "cc_run_skip", work / "cc_number", work)

    def test_batch_forwards_proof_timings_but_not_other_output(self):
        timing = "case-ns bend proof:fixture 123"
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            plan = folder / "plan.json"
            plan.write_text(json.dumps([dict(function="fixture")]))
            receipt = folder / "receipt.json"
            receipt.write_text(json.dumps(dict(params=None, ir_sha256="ir", artifacts_sha256={"Module.wasm": "wasm"})))
            result = subprocess.CompletedProcess([], 0, f"{receipt}\n", f"{timing}\nother output\n")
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

    def test_partial_proofs_and_their_callees_run_once(self):
        requests = json.loads((check.ROOT / "examples/agreed.json").read_bytes())
        reported = json.loads((check.ROOT / "examples/reported.json").read_bytes())
        names = [row["function"] for row in [*requests, *reported]]
        full = json.loads(check.COMPILER_PLAN.read_bytes())
        by_name = {r["function"]: r for r in [*requests, *reported, *full]}
        expected = set(names)
        pending = list(names)
        while pending:
            new = {n.lstrip("+") for n in by_name[pending.pop()].get("known", ())} - expected
            pending.extend(new)
            expected.update(new)
        scheduled = []

        def batch(source, plan, *, options):
            self.assertEqual(options, ["--check-known"])
            rows = json.loads(plan.read_bytes())
            members = {row["function"] for row in rows}
            for row in rows:
                self.assertTrue({n.lstrip("+") for n in row.get("known", ())} <= members)
            scheduled.extend(members)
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
              patch("read_rehash.check") as rehash,
              patch("list_rehash.check") as rebuild,
              patch("counting_rows.check") as counted,
              patch("fresh_remove.check") as fresh,
              patch("known_calls.writers", return_value=(1, 1)) as writers):
            for group in (check.agreed_1, check.agreed_2, check.agreed_3):
                group(Path(tmp))
            rehash.assert_called_once_with(Path(tmp) / "life_reads_rehash")
            rebuild.assert_called_once_with(Path(tmp) / "life_list_rehash")
            self.assertCountEqual([c.args[0].name for c in counted.call_args_list],
                                  ["check_binding_at", "check_interval_at"])
            fresh.assert_called_once_with(Path(tmp) / "lin_fresh_remove")
            writers.assert_called_once_with(Path(tmp) / "cc_run_skip", Path(tmp) / "cc_number", Path(tmp))
            self.assertCountEqual([c.args[-1].name for c in run.call_args_list], names)
        self.assertCountEqual(scheduled, expected)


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
