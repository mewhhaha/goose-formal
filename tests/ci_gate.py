"""Exercise shard accounting with synthetic records and no proof toolchain."""

from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import random
import sys
import tempfile
from threading import Barrier
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import ci_compiler, ci_gate
from trusted import capture, modulecheck, variables


class Selection(unittest.TestCase):
    class Nodes(list):
        scans = 0

        def __iter__(self):
            self.scans += 1
            return super().__iter__()

    def setUp(self):
        # Two modules declare read. The first also declares another function.
        self.nodes = self.Nodes([
            dict(id=0, kind=0, token=0, first=1),
            dict(id=1, kind=3, token=1, first=5, next=2),
            dict(id=2, kind=3, token=2, first=-1, next=-1),
            dict(id=3, kind=0, token=3, first=4),
            dict(id=4, kind=3, token=4, first=-1, next=-1),
            dict(id=5, kind=4, type_id=5, next=-1),
        ])
        names = ["main", "read", "other", "library", "read"]
        self.tokens = [dict(id=i, source=int(i >= 3), text=name) for i, name in enumerate(names)]
        self.ir = dict(nodes=self.nodes, tokens=self.tokens)
        self.select = capture.Selector(self.ir).select

    def test_one_lazy_scan_per_batch(self):
        self.assertEqual(self.nodes.scans, 0)
        self.assertIs(self.select("read"), self.nodes[1])
        self.assertIs(self.select("read", module=1), self.nodes[4])
        self.assertIs(self.select("other"), self.nodes[2])
        self.assertEqual(self.nodes.scans, 1)

    def test_first_call_by_index(self):
        """The index finds the same call as a search, also where an overlay changes or adds rows."""
        rng = random.Random(7)
        call = lambda i: dict(id=i, kind=rng.choice((20, 20, 17)), symbol=rng.randrange(4), first=rng.choice((-1, 0)))
        for _ in range(300):
            rows = [call(i) for i in range(rng.randrange(1, 12))]
            plain, indexed = rows, variables.Nodes(rows)
            for _ in range(rng.randrange(3)):
                plain, indexed = variables.Overlay(plain), variables.Overlay(indexed)
                for _ in range(rng.randrange(4)):
                    i = rng.randrange(len(plain))
                    changed = {k: v for k, v in call(i).items() if k != "id"}
                    for table in (plain, indexed):
                        table.change(i, **changed)
                added = {k: v for k, v in call(0).items() if k != "id"}
                for table in (plain, indexed):
                    table.add(**added)
            for symbol in range(4):
                found = next((n for n in plain if n["kind"] == 20 and n["symbol"] == symbol and n["first"] >= 0), None)
                self.assertEqual(variables.first_call(indexed, symbol), found)
                self.assertEqual(variables.first_call(plain, symbol), found)
        # A callee is read through its caller's table, which records what was read.
        rows = variables.Nodes([dict(id=0, kind=17, symbol=1, first=0), dict(id=1, kind=20, symbol=1, first=0)])
        table = capture.ReadTable(rows)
        self.assertEqual(variables.first_call(table, 1), rows[1])
        self.assertEqual(list(table.used), [0, 1])

    def test_isolated_parses_and_fresh_one_off(self):
        self.assertIs(self.select("read"), self.nodes[1])
        other = json.loads(json.dumps(self.ir))
        other["nodes"][0]["first"] = 2
        with self.assertRaisesRegex(ValueError, "no matching top-level function"):
            capture.Selector(other).select("read")
        self.assertIs(self.select("read"), self.nodes[1])
        self.assertIs(capture.select(self.ir, "read", "i64"), self.nodes[1])
        self.nodes.append(dict(id=6, kind=0, token=0, first=1))
        with self.assertRaisesRegex(ValueError, "expected exactly one matching module"):
            capture.select(self.ir, "read")

    def test_candidate_and_overloads_rechecked(self):
        self.assertIs(self.select("read"), self.nodes[1])
        self.tokens[2]["text"] = "read"
        with self.assertRaisesRegex(ValueError, "ambiguous function"):
            self.select("read")
        self.assertIs(self.select("read", " i64 "), self.nodes[1])
        self.assertIs(self.select("read", ""), self.nodes[2])
        with self.assertRaisesRegex(ValueError, "no matching top-level function"):
            self.select("read", "bool")
        self.tokens[2]["source"] = 1
        self.assertIs(self.select("read"), self.nodes[1])

    def test_all_module_tokens_rechecked(self):
        self.select("read")
        self.tokens[3]["source"] = 0
        with self.assertRaisesRegex(ValueError, "expected exactly one matching module"):
            self.select("read")
        self.tokens[3]["source"] = 1
        self.nodes[3]["token"] = 99
        with self.assertRaisesRegex(ValueError, "invalid table link 99"):
            self.select("read")

    def test_declaration_tail_after_match(self):
        self.select("read")
        for link, error in [(1, "cyclic node list"), (99, "invalid table link 99")]:
            self.nodes[2]["next"] = link
            with self.subTest(link=link), self.assertRaisesRegex(ValueError, error):
                self.select("read")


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
        record["result"] = ci_gate.COMMANDS[shard][:-1]
        file.write_text(json.dumps(record))
        with self.assertRaisesRegex(ValueError, "digest"):
            ci_gate.collect("regression", self.directory, pins)
        key = shard.replace("-", "_")
        pins[key] = sha256(file.read_bytes()).hexdigest()
        parts = ci_gate.collect("regression", self.directory, pins)
        with self.assertRaisesRegex(ValueError, "missing checks of regression-interfaces"):
            ci_gate.regression(parts)
        record["binding"]["assignment"] = record["result"]
        file.write_text(json.dumps(record))
        pins[key] = sha256(file.read_bytes()).hexdigest()
        with self.assertRaisesRegex(ValueError, "provenance"):
            ci_gate.collect("regression", self.directory, pins)


class Scheduling(unittest.TestCase):
    def test_long_proofs_get_separate_shards(self):
        names = ["long0", "long1", "slow0", "slow1", "medium", "new"]
        with patch.multiple(ci_compiler, SHARDS=3, VERY_SLOW={"long0", "long1"},
                            SLOW={"slow0", "slow1"}, MEDIUM={"medium"}, RUNTIME_SECONDS={}):
            owner = ci_compiler.partition(names)
            self.assertNotEqual(owner["long0"], owner["long1"])
            self.assertEqual(len({owner["slow0"], owner["slow1"], owner["medium"]}), 1)
            self.assertEqual(len(set(owner.values())), 3)

    def test_weighted_plan(self):
        names = ["new0", "heavy", "new1", "new2", "medium1", "new3", "new4", "new5", "medium2"]
        requests = [SimpleNamespace(function=name) for name in names]
        with (patch.multiple(ci_compiler, SHARDS=3, SLOW={"heavy"}, MEDIUM={"medium1", "medium2"},
                             RUNTIME_SECONDS={"heavy": 12, "medium1": 6, "medium2": 6}),
              patch.object(ci_compiler.cli, "read_plan", return_value=requests)):
            self.assertEqual(ci_compiler.cost("new0"), 1)
            jobs = ci_compiler.plan()
            self.assertEqual(jobs, ci_compiler.plan())
            self.assertCountEqual([name for group in jobs.values() for name in group], names)
            self.assertEqual(len(jobs), 3)
            for group in jobs.values():
                self.assertEqual(group, sorted(group, key=names.index))
                self.assertEqual(sum(map(ci_compiler.cost, group)), 6)

    def test_examples_follow_their_proofs(self):
        proofs, examples = ci_compiler.plan(), ci_gate.ci_regression.plan()
        count = ci_compiler.EXAMPLES
        for i in range(ci_compiler.SHARDS):
            parts = [examples[f"regression-examples-{i * count + j}"]["roots"] for j in range(1, count + 1)]
            self.assertCountEqual(proofs[f"compiler-{i + 1}"], sum(parts, []))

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
