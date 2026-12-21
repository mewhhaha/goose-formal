"""Exercise shard accounting with synthetic records and no proof toolchain."""

from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import sys
import tempfile
from threading import Barrier
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import ci_compiler, ci_gate
from trusted import modulecheck


class Collection(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        env = patch.dict(os.environ, clear=True, GITHUB_RUN_ID="17", GITHUB_RUN_ATTEMPT="2",
                         CI_CONTEXT_SHA256="a" * 64, CI_TOOLS_SHA256="b" * 64)
        env.start()
        self.addCleanup(env.stop)

    def fixtures(self, lane):
        pins = {}
        for name in ci_gate.assignments(lane):
            folder = self.directory / ("17-2-" + name)
            folder.mkdir()
            if lane == "compiler":
                (folder / "members").mkdir()
            record = dict(binding=ci_gate.binding(lane, name), result=name)
            data = json.dumps(record).encode()
            (folder / "result.json").write_bytes(data)
            pins[name.replace("-", "_")] = sha256(data).hexdigest()
        return pins

    def test_outputs(self):
        pins = self.fixtures("compiler")
        parts = ci_gate.collect("compiler", self.directory, dict(reversed(pins.items())))
        self.assertEqual(set(parts), set(ci_gate.assignments("compiler")))
        self.assertTrue(all(name == result for name, (result, _) in parts.items()))
        first, second, *_ = pins
        for wrong in (dict(list(pins.items())[1:]), dict(pins, extra=pins[first]),
                      pins | {first: pins[second], second: pins[first]}):
            with self.assertRaises(ValueError):
                ci_gate.collect("compiler", self.directory, wrong)

    def test_wrong_attempt_or_input(self):
        pins = self.fixtures("regression")
        for change in (dict(GITHUB_RUN_ATTEMPT="3"), dict(GITHUB_RUN_ID="18"),
                       dict(CI_TOOLS_SHA256="c" * 64), dict(CI_CONTEXT_SHA256="d" * 64)):
            with patch.dict(os.environ, change), self.assertRaises(ValueError):
                ci_gate.collect("regression", self.directory, pins)

    def test_missing_or_extra_artifact(self):
        pins = self.fixtures("compiler")
        extra = self.directory / "unexpected"
        extra.mkdir()
        with self.assertRaises(ValueError):
            ci_gate.collect("compiler", self.directory, pins)
        extra.rmdir()
        (next(self.directory.iterdir()) / "members").rmdir()
        with self.assertRaises(ValueError):
            ci_gate.collect("compiler", self.directory, pins)

    def test_changed_assignment_or_omitted_negative(self):
        pins = self.fixtures("regression")
        shard = ci_gate.INTERFACES
        file = self.directory / ("17-2-" + shard) / "result.json"
        record = json.loads(file.read_bytes())
        record["result"] = ci_gate.WRITERS[:-1]
        file.write_text(json.dumps(record))
        with self.assertRaisesRegex(ValueError, "digest"):
            ci_gate.collect("regression", self.directory, pins)
        key = shard.replace("-", "_")
        pins[key] = sha256(file.read_bytes()).hexdigest()
        parts = ci_gate.collect("regression", self.directory, pins)
        with self.assertRaisesRegex(ValueError, "fixed writer"):
            ci_gate.regression(parts)
        record["binding"]["assignment"] = record["result"]
        file.write_text(json.dumps(record))
        pins[key] = sha256(file.read_bytes()).hexdigest()
        with self.assertRaisesRegex(ValueError, "provenance"):
            ci_gate.collect("regression", self.directory, pins)


class Scheduling(unittest.TestCase):
    def test_dispatch_only_reorders_work(self):
        for lane in ("compiler", "regression"):
            self.assertCountEqual(ci_gate.dispatch(lane), ci_gate.assignments(lane).keys())
        self.assertEqual(ci_gate.dispatch("compiler"), list(ci_gate.assignments("compiler")))
        first = ci_gate.dispatch("regression")[:6]
        self.assertCountEqual(first, ["regression-core", "regression-arithmetic",
                                     *(f"regression-examples-{i}" for i in range(1, 5))])

    def test_weighted_plan(self):
        names = ["new0", "heavy", "new1", "new2", "medium1", "new3", "new4", "new5", "medium2"]
        requests = [SimpleNamespace(function=name) for name in names]
        with (patch.multiple(ci_compiler, SHARDS=3, SLOW={"heavy"}, MEDIUM={"medium1", "medium2"}),
              patch.object(ci_compiler.cli, "read_plan", return_value=requests)):
            self.assertEqual(ci_compiler.cost("new0"), 1)
            jobs = ci_compiler.plan()
            self.assertEqual(jobs, ci_compiler.plan())
            self.assertCountEqual([name for group in jobs.values() for name in group], names)
            self.assertEqual(len(jobs), 3)
            for group in jobs.values():
                self.assertEqual(group, sorted(group, key=names.index))
                self.assertEqual(sum(map(ci_compiler.cost, group)), 6)

    def simulate(self, parallel, *, failure=None, self_compile=True):
        run = ci_compiler.cli.run_compiler
        programs = [(f"program{i}", dict(source=f"source{i}", functions=[i])) for i in range(5)]
        # Require real overlap on the successful parallel path without timing it.
        barrier = Barrier(2, timeout=5) if parallel and self_compile and not failure else None
        calls = []

        def compare(command, path, original):
            calls.append(path)
            if barrier and path in ("compiler", "program0"):
                barrier.wait()
            if path == failure:
                raise ValueError(f"failed {path}")
            return {"wasm_sha256": sha256(path.encode()).hexdigest()}

        with patch.dict(run.__globals__, compare_program=compare), redirect_stdout(StringIO()):
            result = run(["fixture"], "compiler", {}, self_compile, iter(programs), parallel=parallel)
        expected = [name for name, _ in programs]
        self.assertCountEqual(calls, (["compiler"] if self_compile else []) + expected)
        self.assertEqual([row["module"] for row in result[1]], expected)
        return result

    def test_parallel_matches_serial(self):
        serial = self.simulate(False)
        self.assertEqual(serial[0]["regions_sha256"], modulecheck.REGIONS_SHA256)
        self.assertEqual(self.simulate(True), serial)
        self.assertEqual(self.simulate(True, self_compile=False), (None, serial[1]))

    def test_comparison_errors_propagate(self):
        for parallel in (False, True):
            for failure in ("compiler", "program3"):
                with self.subTest(parallel=parallel, failure=failure), self.assertRaisesRegex(ValueError, failure):
                    self.simulate(parallel, failure=failure)


class Compiler(unittest.TestCase):
    def setUp(self):
        self.names = ["first", "second"]
        hashes = dict(first="1" * 64, second="2" * 64)
        entries = [dict(function=name, root=i, receipt_sha256=hashes[name]) for i, name in enumerate(self.names)]
        hosted = modulecheck.hosted_flags(modulecheck.SELFHOST_PAGES)
        flags = ["--library", "-O2", *hosted, "--check", "--dump-ir"]
        self.result = dict(entries=entries, reproduced=hashes, identity=dict(flags=flags))
        ci_compiler.validate(self.names, self.result)

    def test_missing_or_duplicate_members(self):
        first, second = self.result["entries"]
        for entries in ([first], [first, first], [first, dict(second, root=first["root"])]):
            with self.assertRaisesRegex(ValueError, "membership"):
                ci_compiler.validate(self.names, dict(self.result, entries=entries))

    def test_profile(self):
        for pages in (None, modulecheck.LEGACY_HOSTED_PAGES):
            flags = ["--library", "-O2", *modulecheck.hosted_flags(pages), "--check", "--dump-ir"]
            with self.assertRaisesRegex(ValueError, "profile"):
                ci_compiler.validate(self.names, dict(self.result, identity=dict(flags=flags)))

    def test_replay_evidence(self):
        hashes = self.result["reproduced"]
        for wrong in (dict(first=hashes["first"]), dict(hashes, second="3" * 64), dict(hashes, third="4" * 64)):
            with self.assertRaisesRegex(ValueError, "replay"):
                ci_compiler.validate(self.names, dict(self.result, reproduced=wrong))


if __name__ == "__main__":
    unittest.main()
