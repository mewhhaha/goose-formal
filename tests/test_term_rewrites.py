"""Replacement and substitution on shared proof terms."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proof_paths import replace
from proof_terms import FUNCTION, Term, rebuilt, substitute


class TermRewrites(unittest.TestCase):
    def test_numeric_target(self):
        zero, one, x = Term("#", (0,)), Term("#", (1,)), Term("$x")
        target = Term("#", (0,))
        for rewrite in (replace, substitute):
            with self.subTest(rewrite=rewrite.__name__, where="root"):
                self.assertIs(rewrite(zero, target, x), x)
            with self.subTest(rewrite=rewrite.__name__, where="argument"):
                expr = Term("Nat.add", (zero, one))
                self.assertEqual(rewrite(expr, target, x), Term("Nat.add", (x, one)))

    def test_substitute_respects_shadowing(self):
        x, y, zero = Term("$x"), Term("$y"), Term("#", (0,))
        body = Term("Nat.add", (x, zero))
        bound = Term(FUNCTION, (x, body))
        free = Term(FUNCTION, (y, body))
        pair = Term(".Pair", (free, bound))
        changed = Term(FUNCTION, (y, Term("Nat.add", (zero, zero))))
        self.assertEqual(substitute(pair, x, zero), Term(".Pair", (changed, bound)))
        self.assertEqual(substitute(bound, zero, y), Term(FUNCTION, (x, Term("Nat.add", (x, y)))))

    def test_shared_parts_are_visited_once(self):
        zero, x = Term("#", (0,)), Term("$x")
        add = Term("Nat.add", (zero, zero))
        pair = Term(".Pair", (add, add))
        seen = []

        def stop(part):
            seen.append(part)
            return x if part == zero else None

        left, right = rebuilt(pair, stop=stop).args
        self.assertEqual(seen, [pair, add, zero])
        self.assertIs(left, right)
        self.assertEqual(left, Term("Nat.add", (x, x)))

    def test_unmatched_number_stays_a_leaf(self):
        one = Term("#", (1,))
        seen = []
        self.assertIs(rebuilt(one, change=self.fail, stop=seen.append), one)
        self.assertEqual(seen, [one])


if __name__ == "__main__":
    unittest.main()
