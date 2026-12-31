"""Check the comparison of call conditions with their callees' entries."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import manifest
from tools.check_calls import canonical, problems
from tools.specializations import inspect_calls
from trusted import modulecheck
from trusted.capture import behind_rows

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
        for condition in (canonical(True), NEEDS):
            caller = member("caller", (1, 9, "load_copy"), rules={1: condition})
            actual = errors({**members, 2: caller}, {9: 1})
            if condition == NEEDS:
                self.assertEqual(actual, [])
            else:
                self.assertIn("load_copy has a different call condition", actual[0])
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

    def test_queries_that_return_a_row(self):
        """Such a query and what only it calls needs no proof of its own. What the caller reaches as well does."""
        def capture(calls):
            # Function k is node 10k with its body behind it. Its name has the symbol k.
            nodes = []
            for k, called in calls.items():
                nodes.append(dict(id=10 * k, kind=3, symbol=k, flags=0, left=-1, right=10 * k + 1, first=-1, third=-1, next=-1))
                nodes.append(dict(id=10 * k + 1, kind=11, symbol=-1, left=-1, right=-1, first=10 * k + 2, third=-1, next=-1))
                nodes += [dict(id=10 * k + 2 + i, kind=20, symbol=c, left=-1, right=-1, first=-1, third=-1,
                               next=10 * k + 3 + i if i + 1 < len(called) else -1) for i, c in enumerate(called)]
            functions = [dict(index=k, root=10 * k, function=f"f{k}", **({"row_result": [7, "const Row&"]} if k == 2 else {}))
                         for k in calls]
            return dict(nodes=nodes, functions=functions)

        self.assertEqual(behind_rows(capture({1: [2], 2: [3], 3: [4], 4: []})), {20, 30, 40})
        self.assertEqual(behind_rows(capture({1: [2, 4], 2: [3], 3: [4], 4: []})), {20, 30})
        self.assertEqual(behind_rows(capture({1: [3], 3: [2], 2: []})), {20})
        with tempfile.TemporaryDirectory() as folder:
            taken = json.dumps(capture({1: [2], 2: [3], 3: []})).encode()
            path = modulecheck.member(Path(folder), 10)
            path.parent.mkdir(parents=True)
            (path.parent / "capture.json").write_bytes(taken)

            def summary(**receipt):
                path.write_text(json.dumps(dict(format=8, checks={}, artifacts_sha256={
                    "capture.json": hashlib.sha256(taken).hexdigest()}, **receipt)))
                return modulecheck._match_calls(Path(folder), [dict(
                    root=10, function="f1", receipt_sha256=hashlib.sha256(path.read_bytes()).hexdigest())])[0]

            found = summary()
            self.assertEqual((found["pairs"], found["row_query"]), (2, 2))
            # The list of generated functions leaves such queries out, as the report does.
            report, archive = Path(folder) / "manifest.json", dict(functions=[dict(
                root=10, function="f1", receipt_sha256=hashlib.sha256(path.read_bytes()).hexdigest())])
            calls = [dict(root=root, function=f"f{root // 10}", status="row query") for root in (20, 30)]
            report.write_text(json.dumps(dict(functions=[dict(root=10, captured_calls=calls)])))
            self.assertEqual(inspect_calls(report, Path(folder) / "module.json", archive, None, None, {}), [])
            calls[1]["status"] = "outside plan"
            report.write_text(json.dumps(dict(functions=[dict(root=10, captured_calls=calls)])))
            with self.assertRaisesRegex(ValueError, "outside-plan calls"):
                inspect_calls(report, Path(folder) / "module.json", archive, None, None, {})
            with self.assertRaisesRegex(ValueError, "no statement of when there is an answer"):
                summary(partial=True)

    def test_conditional_specializations_in_manifest(self):
        members = {1: dict(requires={"requires": True}), 2: dict(requires=None)}
        # Two callers use the same guarded receiver. One ordinary transfer
        # and a separately proved generic leaf are both unconditional.
        calls = dict(pairs=7, conditional=3, unconditional=3, other_table=0, row_query=1,
                     specialized_pairs=4, specializations=[
                         dict(root=10, origin=1), dict(root=20, origin=2),
                         dict(root=30, origin=3, proof_sha256="a" * 64)])
        uses = Counter({10: 2, 20: 1, 30: 1})
        pairs = Counter({"matches": 1, "unconditional": 1, "specialization": 4, "row query": 1})
        manifest.check_call_totals(calls, members, uses, pairs)
        for wrong in (dict(conditional=2, unconditional=4), dict(specialized_pairs=3), dict(pairs=6)):
            with self.assertRaisesRegex(ValueError, "inconsistent compiler call totals"):
                manifest.check_call_totals({**calls, **wrong}, members, uses, pairs)

    def test_selected_callers(self):
        members = {1: member("load", entry=NEEDS), 2: member("a", (1, 1, "load")), 3: member("b", (1, 1, "load"))}
        self.assertEqual(len(errors(members, only=["a"])), 1)

    def test_booleans_differ_from_integers(self):
        self.assertNotEqual(canonical(True), canonical(1))


if __name__ == "__main__":
    unittest.main()
