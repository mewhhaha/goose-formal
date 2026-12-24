"""Check that every refused function is named, and that no refusal is lost."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_readers import refused

FUNCTIONS = [(f"f{i}", str(i)) for i in range(9)]


class Refusals(unittest.TestCase):
    def test_every_refused_function_is_named(self):
        bad = {"f0": "loop", "f4": "record", "f8": "slice"}
        read = lambda group: next((bad[name] for name, _ in group if name in bad), None)
        self.assertEqual(refused(read, FUNCTIONS), list(bad.items()))

    def test_accepted_plan_is_read_once(self):
        groups = []
        self.assertEqual(refused(groups.append, FUNCTIONS), [])
        self.assertEqual(groups, [FUNCTIONS])

    def test_functions_refused_only_together(self):
        read = lambda group: "too many" if len(group) == 9 else None
        self.assertEqual(refused(read, FUNCTIONS), [("f0 to f8", "only refused together: too many")])


if __name__ == "__main__":
    unittest.main()
