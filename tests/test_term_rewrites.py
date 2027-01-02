"""Replacement and substitution on shared proof terms."""
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from proof_paths import Search, argument_flags, replace
from proof_sharing import DEFINITION, MANY, USE, Definitions, binders, bound, named, shared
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

    def test_draft_sign_mask_is_a_single_word_shift(self):
        from proof_drafts import sign_mask

        def shifted(value, width=32, bit=31, amount=31):
            word, top, count = (Term("#", (n,)) for n in (width, bit, amount))
            wide = Term("Bits_3a_extend", (top, word, value))
            shift = Term("Semantics_3a_signed__shift", (wide, count))
            return Term("Bits_3a_low", (word, shift))

        x, y = Term("$x"), Term("$y")
        mask = shifted(x)
        uses = Term("Bits_3a_intersect", (mask, x))
        self.assertEqual(sign_mask((y, uses, mask)), (mask, x))
        self.assertIsNone(sign_mask((y, uses, shifted(y))))
        self.assertIsNone(sign_mask(shifted(x, width=64)))
        self.assertIsNone(sign_mask(shifted(x, bit=30)))
        self.assertIsNone(sign_mask(shifted(x, amount=30)))

    def test_scanning_updated_rows(self):
        from proof_loops import revises_walked_rows

        by_row = {"limit": ["rows", 0, 8], "loops": []}
        indirect = {"limit": ["rows", 0, 77], "loops": []}
        stores = {"revises": [8, 60], "calls": [{"kind": "whole", "fields": [8, 60]}]}
        self.assertTrue(revises_walked_rows([by_row], stores))
        self.assertFalse(revises_walked_rows([indirect], stores))
        self.assertFalse(revises_walked_rows([by_row, indirect], stores))
        self.assertFalse(revises_walked_rows([{**by_row, "loops": [indirect]}], stores))
        self.assertFalse(revises_walked_rows([by_row], {**stores, "written": 1}))
        self.assertFalse(revises_walked_rows([by_row], {**stores, "calls": [{"kind": "whole", "fields": [60]}]}))
        self.assertFalse(revises_walked_rows([by_row], {**stores, "calls": []}))
        self.assertFalse(revises_walked_rows([by_row], None))

    def test_record_walk_keeps_the_entry_condition_fixed(self):
        from proof_loops import comparison_body

        bound = Term(".Succ", (Term("$rows"),))
        update = Term("Goose_3a_descend", (bound, Term("#", (0,)), Term("$body")))
        body = Term(".Goose_3a_Expanded", (update,))
        test = Term(".Goose_3a_Length", (Term("$field"),))
        opened = comparison_body(body, {update})
        self.assertEqual(opened.args[0].args[0], Term("$rounds"))
        self.assertEqual(replace(opened, Term("$rounds"), bound), body)
        self.assertIsNone(comparison_body(test, {update}))
        self.assertEqual(comparison_body(test, {update}, allow_fixed=True), test)

    def test_repeated_record_is_rewritten_once(self):
        from proof_loops import Rounds, stated_record

        def result(key):
            field = Term(".Semantics_3a_Field", (Term("#", (key,)), Term(".Semantics_3a_Table", (Term("$rows"),)),
                                                 Term(".Semantics_3a_EmptyRecord")))
            return Term(".Semantics_3a_Good", (field,))

        row, other = result(8), result(58)
        text = Rounds({"rows": "List<&2,List<&2,Nat>>"}, "round")
        left = Term("$machine")
        right = Term("Semantics_3a_seq", (row, row))
        self.assertEqual(stated_record(text, left, right, "next"), "next")
        text.names[row] = "shared(rows)"
        proof = stated_record(text, left, right, "next")
        self.assertEqual(proof.count("shared(rows)"), 1)
        self.assertIn("{machine == S.seq(_, _) : S.Value}", proof)
        self.assertTrue(proof.endswith("  next"))
        text.names[other] = "another(rows)"
        mixed = Term(right.name, (row, other))
        self.assertEqual(stated_record(text, left, mixed, "next"), "next")

    def test_guarded_row_budget(self):
        from proof_loops import sizing_after_test

        zero = Term("#", (0,))
        bound = Term(".Succ", (Term("$rows"),))
        trip = Term(".Wasm_3a_Trip", (bound, Term(".Wasm_3a_NoTrips"), Term(".Wasm_3a_NoTrips")))
        update = Term("Goose_3a_descend", (bound, zero, Term("$update")))
        following = Term("Goose_3a_descend", (bound, zero, Term("$other")))

        def guarded(first):
            active = Term("Semantics_3a_seq", (first, following))
            return Term("Semantics_3a_choose", (Term("$test"), Term("$unchanged"), active))

        # Carry the guard and following loop intact through the entry proof.
        params = {"rows": "Nat"}
        changed, _ = sizing_after_test("runs", params, trip, guarded(update))
        symbolic = Term(update.name, (Term("$turns"), *update.args[1:]))
        self.assertEqual(changed, guarded(symbolic))
        self.assertIsNone(sizing_after_test("runs", params, trip, changed))

    def test_suspended_calls_follow_the_same_guards(self):
        from proof_loops import Loop

        def fork(guard, left, right):
            return Term("Semantics_3a_choose", (guard, left, right))

        a, b = Term("$first"), Term("$second")
        run, other, done = Term("$run"), Term("$other"), Term("$done")
        failed = Term(".Semantics_3a_Fault")
        before = fork(a, run, fork(b, run, other))
        after = fork(a, done, fork(b, done, failed))
        waiting = {run, other}
        self.assertEqual(Loop.branch_answers(before, after, waiting), {run: done, other: failed})
        # A conflicting branch or changed guard must not supply a result.
        self.assertEqual(Loop.branch_answers(before, fork(a, failed, after.args[2]), waiting), {})
        self.assertEqual(Loop.branch_answers(before, fork(b, done, after.args[2]), waiting), {})

    def test_grouped_turns_keep_remaining_fuel(self):
        from unittest.mock import Mock
        from proof_stages import Sections

        sections = Sections(Book(""), {})
        sections.stride = 32
        args = (Term("$state"), Term("$code"), Term("$plan"), Term("$rest"))
        walk = Term(".Wasm_3a_Walk", args)
        frame = tuple(Term("$" + name) for name in ("depth", "record", "fields", "keys", "m", "limit"))
        run = sections.run(Term("$fuel"), walk, frame)
        chosen = Term("Semantics_3a_choose", (Term("$test"), run, run))
        for fuel, expected in ((7, 7), (32, 32), (99, 32)):
            with self.subTest(fuel=fuel):
                sections.turn = Mock(return_value=chosen)
                used, value, runs, _ = sections.leap(fuel, walk, frame)
                sections.turn.assert_called_once_with(walk, frame, expected)
                self.assertEqual(used, expected)
                self.assertIs(value, chosen)
                self.assertEqual(runs, [run, run])

    def test_equal_continuations_share_a_proof_in_each_arm(self):
        from unittest.mock import Mock
        from proof_stages import Sections

        sections = Sections(Book(""), {"m": "Nat"})
        sections.stride = 2
        walk = Term(".Wasm_3a_Walk", (Term("$state"), Term("$code"), Term("$plan"), Term("$rest")))
        frame = tuple(Term("$" + name) for name in ("depth", "record", "fields", "keys", "m", "limit"))
        fuel = Term("$fuel")
        first = sections.run(fuel, walk, frame)
        other = sections.run(fuel, walk, (*frame[:-1], Term("$another_limit")))
        again = sections.run(fuel, walk, frame)
        inner = Term("Semantics_3a_choose", (Term("$second"), other, again))
        fork = Term("Semantics_3a_choose", (Term("$first"), first, inner))
        sections.turn = Mock(side_effect=[fork, Term("$x"), Term("$y")])
        proof, _ = sections.prove(4, walk, frame)
        self.assertEqual(proof, "from0(m)")
        self.assertEqual(sections.turn.call_count, 3)
        join = next(d for d in sections.helpers if d.startswith("def from0("))
        self.assertEqual(join.count("from1(m)"), 2)
        self.assertEqual(join.count("from2(m)"), 1)

    def test_nested_byte_scan_keeps_the_inner_limit(self):
        from types import SimpleNamespace
        from proof_loops import Rounds, call, started_loop

        show = Rounds({}, "", "").show
        size = Term("Semantics_3a_count", (Term("$bytes"),))
        limit = Term(".Succ", (size,))
        none = Term(".Wasm_3a_NoTrips")
        inner = Term(".Wasm_3a_Trip", (limit, none, none))
        outer = Term(".Wasm_3a_Trip", (limit, inner, none))
        machine = Term("Wasm_3a_looped", (Term("$code"), Term("$input"), Term("$mode"),
                                         Term("#", (4,)), outer, Term(".Wasm_3a_NoCallee")))
        lemma = SimpleNamespace(size=size, source_form=False, name="scan")
        origin = SimpleNamespace(show=show, product=False)
        proof = call("scan", show(limit), "code")
        params = {"bytes": "List<&2, Nat>", "code": "W.Code", "input": "W.Locals", "mode": "Nat"}
        args = (params, machine, (lemma, [Term("$code")]), proof, origin, show)
        self.assertIsNone(started_loop(*args))
        step, initial = started_loop(*args, nested=True)
        self.assertIn("W.Trip{limit, " + show(inner), step)
        self.assertIn("scan(limit, code)", step)
        self.assertEqual(initial, call("scan_started", show(limit), *params))
        lemma.size = Term("#", (4,))
        self.assertIsNone(started_loop(*args, nested=True))

    def test_joined_loop_keeps_initial_length_equalities(self):
        from types import SimpleNamespace
        from proof_loops import Rounds, started_loop

        p, q = Term("$p"), Term("$q")
        size = Term("Semantics_3a_rows", (p,))
        bound = Term(".Succ", (size,))
        end = Term(".Wasm_3a_NoTrips")
        trip = Term(".Wasm_3a_Trip", (bound, end, end))
        lemma = SimpleNamespace(name="scan", size=size, kept={"x": p, "y": q}, source_form=None)
        params = dict.fromkeys(("p", "q"), "List<&2,List<&2,Nat>>")
        text = Rounds(params, "", "")

        def start(count, proof):
            machine = Term("Wasm_3a_run__joined__looped", (Term(".Nil"), count, Term(".Wasm_3a_NoCallee")))
            return started_loop(params, machine, (lemma, (p, q)), proof, text, text.show)

        proof = "scan(1n+S.rows(p), p, q, {==}, {==})"
        step, call = start(trip, proof)
        self.assertIn("W.Trip{limit, W.NoTrips{}, W.NoTrips{}}", step)
        self.assertIn("scan_right(limit, p, q)", step)
        self.assertIn("scan(limit, p, q, {==}, {==})", step)
        self.assertEqual(call, "scan_started(1n+S.rows(p), p, q)")
        self.assertIsNone(start(trip, "scan(1n+S.rows(p), p, q, {==}, previous)"))
        self.assertIsNone(start(Term(".Wasm_3a_Trip", (bound, trip, end)), proof))

    def test_joined_width_is_also_a_field_key(self):
        from proof_loops import literal_pieces

        machine = "W.run_joined_looped([number159()], [number159(), number160()])"
        pieces = {Term("#", (n,)): (f"number{n}()", "defined") for n in (159, 160, 161)}
        steps = literal_pieces(machine, "answer", pieces)
        self.assertIn("W.run_joined_looped([159n], [159n, _])", steps)
        self.assertIn("W.run_joined_looped([_], [_, number160()])", steps)
        self.assertEqual(steps.count("Unfold.same_number("), 2)
        self.assertNotIn("number161()", steps)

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

    def test_keyed_lookup_excludes_table_writers(self):
        from types import SimpleNamespace
        from proof_loops import keyed_lookup

        def lookup(keys, results, receiver=0, records=2, loops=True):
            capture = SimpleNamespace(keyed=keys, results=results, receiver=receiver, records=range(records))
            return keyed_lookup(capture, loops)

        self.assertTrue(lookup([], [5]))
        self.assertFalse(lookup(None, [5]))
        self.assertFalse(lookup([], [5], receiver=None))
        self.assertFalse(lookup([], [5], records=1))
        self.assertFalse(lookup([], [5], loops=False))
        self.assertFalse(lookup([], []))
        self.assertFalse(lookup([0], [5]))
        self.assertFalse(lookup([0, 1], []))

    def test_keyed_answer_supplies_trips_after_opening(self):
        from proof_loops import Loop, LoopBook, Plan

        plan = Plan(LoopBook(""), {})
        plan.keyed_walk = True
        params = {"n": "Nat", "m": "Nat", "code": "W.Code", "ls": "W.Locals", "flow": "W.Flow"}
        n, m, code, ls, flow = (Term("$" + p) for p in params)
        limit, width = Term(".Succ", (n,)), Term("#", (11,))
        empty = Term(".Wasm_3a_NoTrips")
        trips = Term(".Wasm_3a_Trip", (limit, empty, empty))
        entry = Term("Wasm_3a_looped__answer", (code, ls, m, width, trips, Term(".Wasm_3a_NoCallee")))
        loop = Term("Wasm_3a_rounds__left", (limit, width, code))
        inner = Term("Wasm_3a_looped__within", (loop, flow, m, n))
        end = Term("Wasm_3a_record__and__number", (inner,))
        search = Loop(plan, params, "prefix", "S.Value", {})
        proof = search.ran_to(entry, end)
        helper, = search.helpers
        self.assertIn("W.Trip{trips,", helper)
        self.assertIn("W.rounds_left(trips,", helper)
        self.assertNotIn("1n+n", helper)
        self.assertTrue(proof.endswith(", 1n+n)"))

    def test_keyed_lookup_opens_rows_before_running_the_branches(self):
        from proof_loops import LoopBook, Plan, opened

        plan = Plan(LoopBook(""), {})
        plan.keyed_walk = True
        zero, row = Term("#", (0,)), Term("$row")
        inputs = Term("Capture_3a_inputs", (row,))
        env = Term(".Goose_3a_Bind", (zero, row, Term(".Goose_3a_EmptyEnv")))
        body = Term(".Goose_3a_Integer", (zero,))
        walk = Term(".Goose_3a_LimitedRows", (zero, zero, body))
        size = Term("Semantics_3a_visits", (Term("Semantics_3a_member", (row, zero)),))
        program = Term("Goose_3a_descend", (size, zero, body))

        def branch(expr):
            return Term(".Goose_3a_If", (Term(".Goose_3a_Name", (zero,)), body, expr))

        tree, expanded = branch(walk), branch(Term(".Goose_3a_Expanded", (program,)))
        prepared = Term("Goose_3a_prepare", (tree, inputs))
        known = {prepared: expanded, inputs: env}
        plan.normal = lambda t: known.get(t, t)
        policy = Term(".Semantics_3a_Exact")
        source = Term("Goose_3a_eval", (tree, inputs, policy))
        goal = Term("Goose_3a_execute", (expanded, inputs, policy))
        _, helpers, _ = opened(plan, "lookup", {"row": "S.Value"}, (goal, source), goal,
                               "S.Value", source, "{==}", None)
        proof = "\n".join(helpers)
        self.assertIn("Unfold.rows(", proof)
        self.assertIn("Unfold.chosen(", proof)
        self.assertIn("def lookup_reached(+loop0: G.Expr", proof)
        self.assertIn("lookup_reached(G.descend(", proof)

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

    def test_scans_with_separate_fallback_table(self):
        from proof_loops import scans_separate_tables

        def walk(name):
            return ["while", ["at"], ["field", "p", name], [0], False, ["at"], True]

        self.assertFalse(scans_separate_tables(None))
        self.assertFalse(scans_separate_tables(["if", True, walk("rows"), walk("rows")]))
        self.assertTrue(scans_separate_tables(["if", walk("rows"), True, walk("fallback")]))

    def test_two_entry_scans_keep_their_own_bounds(self):
        from types import SimpleNamespace
        from unittest.mock import patch
        from proof_loops import Rounds, separate_entry_scans

        tree, env, policy = Term("Requires_3a_entry"), Term("Capture_3a_inputs"), Term(".Semantics_3a_Exact")
        entry = Term("Goose_3a_eval", (tree, env, policy))

        def walk(bound):
            return Term("Goose_3a_descend", (Term("$" + bound), Term("#", (0,)), Term("$body")))

        def choice(first, second):
            return Term(".Goose_3a_If", (first, second, second))

        def execute(expr):
            return Term("Goose_3a_execute", (expr, env, policy))

        expanded = choice(walk("n"), walk("m"))
        hidden = choice(Term("$loop0"), Term("$loop1"))
        terms = {Term("Goose_3a_prepare", (tree, env)): expanded,
                 entry: execute(expanded), execute(hidden): execute(hidden)}
        plan = SimpleNamespace(normal=terms.__getitem__)
        types = {"n": "Nat", "m": "Nat", "body": "G.Expr"}
        show = Rounds({}, "", "").show
        with patch("proof_loops.expand", return_value=["expansion"]):
            (_, step, bridge), answer = separate_entry_scans(plan, types, entry, show)
        self.assertIn("+loop0: G.Expr, +loop1: G.Expr", step)
        self.assertNotIn("G.descend(", step)
        self.assertIn("guard_step(n, m, body,G.descend(n, 0n, body), G.descend(m, 0n, body))", bridge)
        self.assertEqual(answer, show(execute(expanded)))
        terms[entry] = execute(choice(walk("n"), walk("k")))
        self.assertIsNone(separate_entry_scans(plan, types, entry, show))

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

    def test_answers_are_written_once(self):
        """A chain of calls that each read three fields of the record before them."""
        def chain(calls):
            rows = "+p0: S.Atom, +p1: List<&2, List<&2, Nat>>"
            text = "def part0(+p0: S.Atom) -> S.Atom:\n  S.Field{0n, S.Word{1n}, p0}\n\n"
            for n in range(1, 2 * calls, 2):
                given = "part0(p0)" if n == 1 else f"part{n - 1}(p0, p1)"
                text += f"def part{n}({rows}) -> S.Atom:\n  S.recall(p0, {given})\n\n"
                for k in range(3):
                    text += f"def read{n}{k}({rows}) -> S.Atom:\n  S.part_at(part{n}(p0, p1), {k}n)\n\n"
                read = ", ".join(f"read{n}{k}(p0, p1)" for k in range(3))
                text += f"def part{n + 1}({rows}) -> S.Atom:\n  S.Field{{{n}n, {read}, p1}}\n\n"
            # These read an earlier record with other arguments.
            text += (f"def other({rows}) -> S.Atom:\n  S.Field{{1n, read10(p0, p1), part2(p1, p0)}}\n\n"
                     f"def nested({rows}) -> S.Atom:\n  S.Field{{2n, read10(p0, p1), part4(S.twice(p0), p1)}}\n\n")
            last = f"part{2 * calls}"
            return text + (f"def law(+q: S.Atom, +p0: S.Atom, +p1: List<&2, List<&2, Nat>>) ->\n"
                           f"  {{{last}(p0, p1) == S.Field{{9n, S.recall(q, {last}(p0, p1)), S.recall(q, {last}(p0, p1))}} : S.Atom}}:\n"
                           f"  %step({last}(q, p1)) : {{S.Field{{_, {last}(p0, p1), {last}(p0, p1)}} == p0 : S.Atom}}\n  done(other(p0, p1), nested(p0, p1))\n")

        def values(text):
            """What the definitions stand for, with a number for each different term."""
            bodies = {m[1]: (list(binders(m[2])), m[3]) for m in re.finditer(
                r"^def (\w+)\((.*?)\) -> Atom:\n((?:  [^\n]*\n)+)", text, re.M)}
            known = {}

            def value(term, scope):
                def called(use):
                    args = [value(x.strip(), scope) for x in use[2].split(",")]
                    if use[1] not in bodies:
                        return known.setdefault((use[1], *args), f"t{len(known)}")
                    if (use[1], *args) in known:
                        return known[use[1], *args]
                    params, body = bodies[use[1]]
                    inner = dict(zip(params, args, strict=True))
                    *lets, result = body.splitlines()
                    for line in lets:
                        name, _, given = line.strip().partition(" = ")
                        inner[name.removeprefix("+")] = value(given, inner)
                    return known.setdefault((use[1], *args), value(result.strip(), inner))

                while (found := USE.search(term)):
                    term = term[:found.start()] + called(found) + term[found.end():]
                term = re.sub(r"\b[a-z]\w*\b", lambda m: scope.get(m[0], m[0]), term)
                return known.setdefault(term, f"t{len(known)}") if not re.fullmatch(r"t\d+", term) else term

            return lambda terms: [value(t, {"p0": "P", "p1": "Q", "q": "R"}) for t in terms]

        small, large = chain(2), chain(10)
        self.assertLess(Definitions(small).paths(), MANY)
        self.assertEqual(shared(small), small)
        self.assertGreater(Definitions(large).paths(), MANY)
        once = shared(large)
        self.assertLess(Definitions(once).paths(), 100)
        # The statement uses the first names, and a call with other arguments stays as it was.
        self.assertIn("  {part20(p0, p1) == answered", once)
        self.assertIn("  %step(part20(q, p1)) : {S.Field{_, part20(p0, p1), part20(p0, p1)} == p0", once)
        self.assertEqual(len(DEFINITION.findall(large)), 53)
        record, = re.findall(r"== (answered\d+\([^()]*\)) :", once)
        # Put both texts in one table, so that equal numbers mean equal terms.
        renamed = re.sub(r"\bread(?=\d)", "oldread", re.sub(r"\bpart(?=\d)", "old", large[:large.index("def other(")]))
        both = values((once + "\n" + renamed).replace("S.", ""))
        self.assertEqual(*both(["part20(p0, p1)", "old20(p0, p1)"]))
        self.assertEqual(*both([record, "Field{9n, recall(q, old20(p0, p1)), recall(q, old20(p0, p1))}"]))
        self.assertEqual(*both(["other(p0, p1)", "Field{1n, oldread10(p0, p1), old2(p1, p0)}"]))
        self.assertEqual(*both(["nested(p0, p1)", "Field{2n, oldread10(p0, p1), old4(twice(p0), p1)}"]))
        self.assertNotEqual(*both(["part20(p0, p1)", "old18(p0, p1)"]))

    def test_only_complete_answers_get_a_name(self):
        answer = "def part0(+p0: S.Atom, +p1: S.Atom) -> S.Atom:\n  S.recall(p0, p0)\n\n"
        # The definition has a parameter that this law lacks.
        self.assertIn("{answered0(p0) == p0 ", named(answer + "def law(+p0: S.Atom) ->\n  {S.recall(p0, p0) == p0 : S.Atom}:\n  {==}\n"))
        bodies = "def law(+p0: S.Atom) ->\n  {p0 == p0 : S.Atom}:\n  step(+f => S.recall(p0, f(p0)))\n"
        self.assertEqual(named(bodies), bodies)
        # A definition of several lines stays as it is, and so does a use inside an argument.
        several = answer + "def part1(+p0: S.Atom, +p1: S.Atom) -> S.Atom:\n  +x = part0(p0, p1)\n  S.Pair{x, x}\n"
        self.assertEqual(bound(several), several)
        reader = "def part1(+p0: S.Atom, +p1: S.Atom) -> S.Atom:\n  S.Pair{part0(p0, p1), p1}\n\n"
        law = "def law(+p0: S.Atom) ->\n  {part1(S.twice(p0), p0) == p0 : S.Atom}:\n  {==}\n"
        self.assertIn("\ndef part1(+p0: S.Atom, +p1: S.Atom) ->", bound(answer + reader + law))
        self.assertIn(law, bound(answer + reader + law))

    def test_unmatched_number_stays_a_leaf(self):
        one = Term("#", (1,))
        seen = []
        self.assertIs(rebuilt(one, change=self.fail, stop=seen.append), one)
        self.assertEqual(seen, [one])


if __name__ == "__main__":
    unittest.main()
