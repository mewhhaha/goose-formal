"""Small checks for compiler migration reports. These comparisons carry no proof credit."""
import csv
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.compare_compilers import (Function, Reader, Source, changes, declaration, function_names,
                                     helper_difference, named_indices, plan, report, runtime_changes)


class Declarations(unittest.TestCase):
    def test_only_the_requested_function(self):
        fragment = b'recursive fn visit(x: i64) {\n  /* } /* } */ */ if x > 0 { print("{"); } // }\n}'
        data = b'fn before() {}\n' + fragment + b'\nfn after() {}\n'
        name = {"text": "visit", "line": 2, "column": 14}
        block = {"text": "{", "line": 2, "column": fragment.index(b"{") + 1}
        self.assertEqual(declaration(data, Source(data), name, block), fragment)

    def test_mismatched_coordinates(self):
        data = b"fn keep() {}"
        name = {"text": "lose", "line": 1, "column": 4}
        block = {"text": "{", "line": 1, "column": 11}
        with self.assertRaisesRegex(ValueError, "differs from source"):
            declaration(data, Source(data), name, block)


class Plans(unittest.TestCase):
    def test_module_and_scope(self):
        full = {"function": "visit", "module": "a.goose"}
        partial = dict(full, module="b.goose", partial=True)
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder / "compiler.json").write_text(json.dumps([full]))
            agreed = folder / "agreed.json"
            agreed.write_text(json.dumps([partial]))
            reported = folder / "reported.json"
            guarded = dict(partial, module="c.goose", assumes="diagnose")
            reported.write_text(json.dumps([guarded]))
            self.assertEqual(plan(folder), {("a.goose", "visit"): "full", ("b.goose", "visit"): "partial",
                                            ("c.goose", "visit"): "reported"})
            reported.write_text(json.dumps([dict(guarded, assumes="")]))
            with self.assertRaisesRegex(ValueError, "wrong plan"):
                plan(folder)
            reported.write_text(json.dumps([guarded]))
            agreed.write_text(json.dumps([dict(full, partial=True)]))
            with self.assertRaisesRegex(ValueError, "duplicate"):
                plan(folder)
            agreed.write_text(json.dumps([dict(partial, partial=False)]))
            with self.assertRaisesRegex(ValueError, "wrong plan"):
                plan(folder)


class Names(unittest.TestCase):
    plain = b"\0asm\1\0\0\0"

    @classmethod
    def named(cls, rows):
        def segment(data):
            return bytes([len(data)]) + data
        names = bytes([len(rows)]) + b"".join(bytes([i]) + segment(n) for i, n in rows)
        return cls.plain + b"\0" + segment(segment(b"name") + b"\1" + segment(names))

    def test_imports_start_and_helpers_are_not_source_functions(self):
        data = self.named([(0, b"f"), (1, b"f"), (2, b"g"), (3, b"f"),
                           (4, b"_start"), (6, b"f")])
        self.assertEqual(function_names(self.plain, data, 1, 6), {"f": [1, 3], "g": [2]})

    def test_reject_incomplete_or_unrelated_names(self):
        for rows in ([(0, b"f")], [(1, b"_start")], [(0, b"f"), (0, b"_start")],
                     [(0, b"_start"), (1, b"_start")], [(0, b"_start"), (2, b"helper")]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                function_names(self.plain, self.named(rows), 0, 2)
        with self.assertRaisesRegex(ValueError, "changed"):
            function_names(self.plain, b"X" + self.named([(0, b"_start")]), 0, 1)
        with self.assertRaises(ValueError):
            function_names(self.plain, self.named([(0, b"_start")]) + b"X", 0, 1)

    def test_only_unique_matching_sites_get_bodies(self):
        declared = {8: ("f", 15, 0), 9: ("unused", 20, 0)}
        site = {"id": 8, "line": 15, "name": "f", "source": "a.goose"}

        def indices(sites, names):
            return named_indices(declared, ["a.goose"], {"function_names": sites}, names)
        self.assertEqual(indices([site], {"f": [4]}), {8: 4})
        self.assertEqual(indices([site], {}), {})
        self.assertEqual(indices([site], {"f": [4, 5]}), {8: None})
        for sites in ([], [site, dict(site, id=12)], [dict(site, source="other.goose")],
                      [dict(site, line=13)], [dict(site, id=99)]):
            with self.subTest(sites=sites):
                self.assertEqual(indices(sites, {"f": [4]}), {8: None})


class Runtime(unittest.TestCase):
    def test_exact_local_and_leb_encoding(self):
        old = "sig\n218001\n208001\n0b"
        self.assertEqual(helper_difference("$read_image", old, old), "same")
        self.assertEqual(helper_difference("$read_image", old, "sig\n228001\n0b"), "local.tee")
        for other in ("228101", "2280", "22800100", "218001", "228001\n0b"):
            with self.subTest(other=other):
                self.assertIsNone(helper_difference("$read_image", old, "sig\n" + other + "\n0b"))

    def test_forward_call_and_operands(self):
        old = "sig\n2000\n4104\ncall $forward\n0b"
        new = "sig\n0b"
        for name in ("$reserve", "$append_image"):
            self.assertEqual(helper_difference(name, old, new), "omitted $forward")
        self.assertIsNone(helper_difference("$other", old, new))
        for key, changed in (("2000", "2001"), ("4104", "4105"), ("call $forward", "call $resolve")):
            self.assertIsNone(helper_difference("$reserve", old.replace(key, changed), new))

    @staticmethod
    def module(*functions):
        class Binary:
            imported = 0
            exports = {0: ["_start"]}
            bodies = ("", *functions)

            def active_segments(self):
                return ()

            def body(self, i):
                return Reader(bytes.fromhex(self.bodies[i])), (b"", b""), {"local_groups": []}
        return Binary()

    @patch("tools.compare_compilers.helpers.check", return_value={1: "$append_uleb", 2: "$append_image"})
    def test_indices_are_local_to_each_build(self, _):
        old = self.module("210120010b", "10010b")
        new = self.module("10020b", "22010b")
        rows, missing = runtime_changes(old, new)
        self.assertEqual(missing, [])
        self.assertEqual([row[:3] for row in rows], [(1, "$append_image", "same"), (2, "$append_uleb", "local.tee")])
        self.assertEqual(runtime_changes(old, self.module("22010b"))[1], ["$append_image"])

    @patch("tools.compare_compilers.helpers.check", return_value={1: "$read_image"})
    def test_refuse_unexplained_dependencies_and_duplicates(self, _):
        old = self.module("210120010b")
        for bodies in (("10010b",), ("10020b", "10010b"), ("10000b",), ("22020b",), ("22010b", "22010b")):
            with self.subTest(bodies=bodies), self.assertRaises(ValueError):
                runtime_changes(old, self.module(*bodies))
        new = self.module("22010b")
        new.exports = {}
        with self.assertRaisesRegex(ValueError, "start wrapper"):
            runtime_changes(old, new)


class Comparisons(unittest.TestCase):
    def setUp(self):
        self.one, self.other = ("a.goose", "f"), ("b.goose", "f")
        self.plan = {self.one: "full", self.other: "partial"}
        self.original = Function("a", (b"", b""), "1")
        self.before = {k: [self.original] for k in self.plan}

    def test_source_signature_and_code_are_independent(self):
        after = {self.other: [Function("a", (b"", b"~"), "2")],
                 self.one: [Function("b", (b"", b""), "1")]}
        self.assertEqual(list(changes(self.plan, self.before, after)), [
            (*self.one, "full", "changed", "same", "same"),
            (*self.other, "partial", "same", "changed", "changed")])

    def test_no_match_is_not_an_unchanged_function(self):
        after = {self.one: [self.original, self.original]}
        self.assertEqual(list(changes(self.plan, self.before, after)), [
            (*self.one, "full", "ambiguous", "", ""),
            (*self.other, "partial", "missing", "", "")])
        after[self.one] = [Function("a", None, None)]
        self.assertEqual(next(changes(self.plan, self.before, after)),
                         (*self.one, "full", "same", "not emitted", "not emitted"))
        after[self.one] = [Function("a", None, None, ambiguous=True)]
        self.assertEqual(next(changes(self.plan, self.before, after)),
                         (*self.one, "full", "same", "ambiguous", "ambiguous"))

    def test_csv_counts_all_rows_and_keeps_diagnostics_separate(self):
        rows = list(changes(self.plan, self.before, {self.other: [self.original]}))
        out, summary = io.StringIO(), io.StringIO()
        report(rows, out, summary)
        parsed = list(csv.reader(io.StringIO(out.getvalue())))
        self.assertEqual(parsed[1:], [list(r) for r in rows])
        self.assertIn("Compared 2 planned functions.", summary.getvalue())
        self.assertIn("1  missing", summary.getvalue())
        self.assertIn("1  same same same", summary.getvalue())

    def test_baseline_must_be_complete(self):
        with self.assertRaisesRegex(ValueError, "baseline"):
            list(changes(self.plan, {self.other: [self.original]}, self.before))


if __name__ == "__main__":
    unittest.main()
