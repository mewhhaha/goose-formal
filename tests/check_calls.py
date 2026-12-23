"""Check the comparison of call conditions with their callees' entries."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_calls import canonical, problems

NEEDS = canonical(["add-safe", "pos", 4])


def member(function, *calls, entry=None, returns=None, rules=(), summaries=()):
    return dict(function=function, contracts=ROOT / f"examples/{function}.json", entry=entry, returns=returns,
                rules=dict(rules), summaries=dict(summaries),
                calls=[dict(index=index, root=root, function=name) for index, root, name in calls])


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

    def test_selected_callers(self):
        members = {1: member("load", entry=NEEDS), 2: member("a", (1, 1, "load")), 3: member("b", (1, 1, "load"))}
        self.assertEqual(len(errors(members, only=["a"])), 1)

    def test_booleans_differ_from_integers(self):
        self.assertNotEqual(canonical(True), canonical(1))


if __name__ == "__main__":
    unittest.main()
