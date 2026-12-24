"""Check the comparison of call conditions with their callees' entries."""

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_calls import canonical, problems
from trusted import modulecheck

NEEDS = canonical(["add-safe", "pos", 4])


def member(function, *calls, entry=None, returns=None, rules=(), summaries=(), same=None):
    """The table that a call passes can follow the function's name."""
    return dict(function=function, contracts=ROOT / f"examples/{function}.json", entry=entry, returns=returns,
                rules=dict(rules), summaries=dict(summaries), same=same,
                calls=[dict(index=index, root=root, function=name, same=next(iter(table), None))
                       for index, root, name, *table in calls])


def errors(members, origins={}, only=()):
    return problems(members, origins, only)[0]


class CallConditions(unittest.TestCase):
    def test_missing_different_and_equal_conditions(self):
        callee = member("load", entry=NEEDS)
        missing = errors({1: callee, 2: member("caller", (1, 1, "load"))})
        self.assertEqual(len(missing), 1)
        self.assertIn("caller -> load has no call condition", missing[0])
        self.assertIn(NEEDS, missing[0])
        other = errors({1: callee, 2: member("caller", (1, 1, "load"), rules={1: canonical(True)})})
        self.assertIn("caller -> load has a different call condition", other[0])
        self.assertEqual(errors({1: callee, 2: member("caller", (1, 1, "load"), rules={1: NEEDS})}), [])

    def test_callee_without_a_precondition(self):
        self.assertEqual(errors({1: member("pure"), 2: member("caller", (1, 1, "pure"))}), [])

    def test_nested_calls_need_their_own_rule(self):
        members = {1: member("load", entry=NEEDS), 2: member("middle", (1, 1, "load"), rules={1: NEEDS}),
                   3: member("top", (1, 2, "middle"), (2, 1, "load"))}
        self.assertEqual(len(errors(members)), 1)
        self.assertIn("top -> load", errors(members)[0])

    def test_generated_instances_follow_their_origin(self):
        members = {1: member("load", entry=NEEDS), 2: member("caller", (1, 9, "load_copy"))}
        self.assertIn("load_copy has no call condition", errors(members, {9: 1})[0])
        self.assertEqual(problems(members, {}), ([], {"load_copy"}))

    def test_return_summaries(self):
        value = canonical(["&", "pos", 1])
        caller = member("caller", (1, 1, "load"), summaries={1: value})
        self.assertIn("no proved return summary", errors({1: member("load"), 2: caller})[0])
        self.assertIn("different return summary", errors({1: member("load", returns=NEEDS), 2: caller})[0])
        self.assertEqual(errors({1: member("load", returns=value), 2: caller}), [])

    def test_calls_with_another_table(self):
        """The callee's own proof is about one table of the record, here field 12."""
        callee = member("store", entry=NEEDS, same=[1, 12, "rows"])
        found = [errors({1: callee, 2: member("caller", (1, 1, "store", [1, field, "rows"]))}) for field in (12, 13)]
        self.assertIn("caller -> store has no call condition", found[0][0])
        self.assertEqual(found[1], [])

    def test_module_counts_calls_with_another_table(self):
        def write(folder, root, functions):
            """An archive entry with a receipt that asks for nothing."""
            nodes = [dict(id=f["root"], flags=0) for f in functions]
            capture = json.dumps(dict(nodes=nodes, functions=functions)).encode()
            path = modulecheck.member(folder, root)
            path.parent.mkdir(parents=True)
            (path.parent / "capture.json").write_bytes(capture)
            path.write_text(json.dumps(dict(format=8, checks={}, artifacts_sha256={
                "capture.json": hashlib.sha256(capture).hexdigest()})))
            return dict(root=root, function=functions[0]["function"], receipt_sha256=hashlib.sha256(path.read_bytes()).hexdigest())

        store = dict(index=0, root=1, function="store", same=[1, 12, "rows"])
        for field, wanted in ((12, (1, 0)), (13, (0, 1))):
            with tempfile.TemporaryDirectory() as folder:
                call = dict(store, index=1, same=[1, field, "rows"])
                archive = [write(Path(folder), 1, [store]),
                           write(Path(folder), 2, [dict(index=0, root=2, function="caller"), call])]
                summary, _ = modulecheck._match_calls(Path(folder), archive)
                self.assertEqual((summary["unconditional"], summary["other_table"]), wanted)
                self.assertEqual(summary["pairs"], 1)
        with tempfile.TemporaryDirectory() as folder:
            call = dict(index=1, root=1, function="store")
            archive = [write(Path(folder), 1, [store]),
                       write(Path(folder), 2, [dict(index=0, root=2, function="caller"), call])]
            with self.assertRaisesRegex(ValueError, "on one side only"):
                modulecheck._match_calls(Path(folder), archive)

    def test_selected_callers(self):
        members = {1: member("load", entry=NEEDS), 2: member("a", (1, 1, "load")), 3: member("b", (1, 1, "load"))}
        self.assertEqual(len(errors(members, only=["a"])), 1)

    def test_booleans_differ_from_integers(self):
        self.assertNotEqual(canonical(True), canonical(1))


if __name__ == "__main__":
    unittest.main()
