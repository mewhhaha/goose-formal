"""Replacement and substitution on shared proof terms."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proof_paths import Search, argument_flags, replace
from proof_terms import FUNCTION, Book, Term, Unsupported, rebuilt, substitute


class TermRewrites(unittest.TestCase):
    def test_mode_case_keeps_the_callee_argument(self):
        flag, decision = Term("$wide"), Term("$decision")
        bit = Term(".Semantics_3a_Bit", (flag,))
        last = Term(".Semantics_3a_Pair", (bit, Term(".Semantics_3a_EmptyRecord")))
        answer = Term("Semantics_3a_recall", (Term("$answers"), last))
        guard = Term("Semantics_3a_choose", (Term(".Semantics_3a_Good", (bit,)), answer, answer))
        flags = argument_flags(guard)
        self.assertEqual(flags, {flag: last})
        params = {"wide": "Bool", "answers": "S.Atom"}
        proof = Search(Book(""), params, "calls", question_flags=flags)
        split = proof.specialize(guard, flag, decision)
        self.assertEqual(split.args[0], replace(guard.args[0], flag, decision))
        self.assertIs(split.args[1], answer)
        self.assertIs(split.args[2], answer)
        self.assertEqual(replace(split, decision, flag), guard)
        ordinary = Search(Book(""), params, "calls")
        self.assertEqual(ordinary.specialize(guard, flag, decision), replace(guard, flag, decision))

    def test_numeric_target(self):
        zero, one, x = Term("#", (0,)), Term("#", (1,)), Term("$x")
        target = Term("#", (0,))
        for rewrite in (replace, substitute):
            with self.subTest(rewrite=rewrite.__name__, where="root"):
                self.assertIs(rewrite(zero, target, x), x)
            with self.subTest(rewrite=rewrite.__name__, where="argument"):
                expr = Term("Nat.add", (zero, one))
                self.assertEqual(rewrite(expr, target, x), Term("Nat.add", (x, one)))

    def test_numeric_replacement_is_not_rewritten(self):
        one = Term("#", (1,))
        expr = Term("Nat.add", (one, Term("#", (1,))))
        # The replacement contains the target. Only rewrite the original terms.
        value = Term(".Succ", (one,))
        for rewrite in (replace, substitute):
            with self.subTest(rewrite=rewrite.__name__):
                left, right = rewrite(expr, one, value).args
                self.assertIs(left, value)
                self.assertIs(right, value)

    def test_apply_literal_abstraction_under_binder(self):
        book = Book("")
        x, y = Term("$x"), Term("$y")
        one, two = Term("#", (1,)), Term("#", (2,))
        body = Term(FUNCTION, (y, Term(".Pair", (y, one))))
        fn = Term(FUNCTION, (x, replace(body, one, x)))
        self.assertEqual(book.applied(fn, two), Term(FUNCTION, (y, Term(".Pair", (y, two)))))
        with self.assertRaisesRegex(Unsupported, "capture"):
            book.applied(fn, y)

    def test_substitute_respects_shadowing(self):
        x, y, zero = Term("$x"), Term("$y"), Term("#", (0,))
        body = Term("Nat.add", (x, zero))
        bound = Term(FUNCTION, (x, body))
        free = Term(FUNCTION, (y, body))
        pair = Term(".Pair", (free, bound))
        changed = Term(FUNCTION, (y, Term("Nat.add", (zero, zero))))
        self.assertEqual(substitute(pair, x, zero), Term(".Pair", (changed, bound)))
        self.assertEqual(substitute(bound, zero, y), Term(FUNCTION, (x, Term("Nat.add", (x, y)))))

    def test_entry_holds_the_whole_walk_until_the_last_step(self):
        from types import SimpleNamespace
        from proof_loops import Rounds, lowered_entry

        tree, env, policy = Term("Requires_3a_entry"), Term("Capture_3a_inputs"), Term(".Semantics_3a_Exact")
        walk = Term("Goose_3a_descend", (Term("$n"), Term("#", (0,)), Term("$body")))
        entry = Term("Goose_3a_eval", (tree, env, policy))

        def execute(expr):
            return Term("Goose_3a_execute", (expr, env, policy))

        # Preparation expands one symbolic walk. Executing Expanded
        # removes that wrapper while leaving the body untouched.
        terms = {
            Term("Goose_3a_prepare", (tree, env)): Term(".Goose_3a_Expanded", (walk,)),
            entry: execute(walk),
            execute(Term(".Goose_3a_Expanded", (Term("$step"),))): execute(Term("$step")),
        }
        plan = SimpleNamespace(initial_magnitude=False, normal=terms.__getitem__)
        types = {"n": "Nat", "body": "G.Expr"}
        show = Rounds({}, "", "").show
        for name in ("guard", "protected"):
            with self.subTest(name=name):
                (step, bridge), answer = lowered_entry(plan, types, entry, show, name=name, strict=True)
                self.assertIn("G.execute(G.Expanded{step}", step)
                self.assertNotIn("G.descend(", step)
                self.assertIn(f"{name}_step(n, body,G.descend(n, 0n, body))", bridge)
                self.assertEqual(answer, show(execute(walk)))

    def test_shared_parts_are_visited_once(self):
        zero, x = Term("#", (0,)), Term("$x")
        add = Term("Nat.add", (zero, Term("#", (0,))))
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
