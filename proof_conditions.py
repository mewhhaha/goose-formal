"""Find an entry condition under which a captured function cannot fail.

The search follows the source evaluation and splits on the same tests as the
proof search. A path that ends in a fault has to be excluded, so the condition
joins, for each such path, the negation of one of its tests. The result is
written in the language of trusted/contracts.py.

Nothing here is trusted. The condition is a proposal: the proof of the
function has to establish it is enough, and a reader has to accept it as an
assumption about the callers.
"""

import json

from proof_paths import Search, abstract, inspect, replace, terms
from proof_terms import Term, Unsupported, variables, wrap
from trusted.contracts import argument_types, parse_contracts

FAULT, GOOD = ".Semantics_3a_Fault", ".Semantics_3a_Good"
SIZE = 12_000
ZERO = Term("#", (0,))
ORDERS = ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32")
LENGTHS = ("Semantics_3a_rows", "Semantics_3a_count")
COMPARISONS = {("LT",): "<", ("EQ", "LT"): "<=", ("EQ",): "==", ("GT",): ">", ("EQ", "GT"): ">=", ("GT", "LT"): "!="}


def number(term):
    return term.args[0] if term.name == "#" else None


def expanded(term):
    """The word that a list of seven-bit groups spells at 32 bits."""
    if term.name != "Bits_3a_expand" or number(term.args[1]) != 32:
        return None
    groups, word, shift = term.args[0], 0, 0
    while groups.name == ".Con":
        word |= number(groups.args[0]) << shift
        groups, shift = groups.args[1], shift + 7
    return word


class Names:
    """Spell a term of the evaluation as an expression of a condition."""

    def __init__(self, capture, env):
        evidence = json.loads(json.dumps(capture.evidence))
        root = evidence["functions"][0]
        slots = {(s["owner"], s["slot"]): s for s in evidence["symbols"].values()}
        args = argument_types(root, [slots[root["root"], i] for i in root["slots"]], evidence)
        values = {}
        while env.name == ".Goose_3a_Bind":
            slot, value, env = env.args
            if value.name == GOOD:
                values.setdefault(number(slot), value.args[0])
        self.known, self.columns = {}, {}
        for key, entry in args.items():
            if isinstance(key, str):
                self.add(key, entry[0], values.get(entry[1]))
                if entry[0] == "table":
                    self.column_names(key, key, args, 2)
            elif isinstance(entry, tuple) and len(entry) == 3:
                field = values.get(entry[1])
                while field is not None and field.name == ".Semantics_3a_Field" and number(field.args[0]) != entry[2]:
                    field = field.args[2]
                if field is not None and field.name == ".Semantics_3a_Field":
                    expr = ["field", *key]
                    self.add(expr, entry[0], field.args[1])
                    if entry[0] == "table":
                        self.column_names(expr, key, args, 3)

    def add(self, expr, kind, atom):
        if atom is not None and atom.args and kind is not None:
            data = atom.args[-1 if kind == "bytes" else 0]
            if variables(data):
                self.known.setdefault(data, (expr, kind))

    def column_names(self, expr, key, args, length):
        prefix = (key,) if length == 2 else key
        self.columns[json.dumps(expr)] = {
            entry[1]: (name[-1], entry[0]) for name, entry in args.items()
            if isinstance(name, tuple) and len(name) == length and name[:-1] == prefix
            and isinstance(entry, tuple) and len(entry) == 2}

    def value(self, term):
        """The expression and its kind, or nothing if conditions cannot say it."""
        if term in self.known:
            return self.known[term]
        if term.name == "#":
            return term.args[0], "literal"
        parts = [self.value(a) for a in term.args] if term.name in OPERATIONS else None
        if parts and all(parts):
            if found := OPERATIONS[term.name](*parts):
                return found
        if term.name in ("Semantics_3a_rows", "Semantics_3a_count"):
            table = self.value(term.args[0])
            return (["len", table[0]], "i64") if table and table[1] in ("table", "bytes") else None
        if term.name == "Semantics_3a_cell" and term.args[0].name == "Semantics_3a_row__at":
            table, index = map(self.value, term.args[0].args)
            if not table or table[1] != "table" or not index or index[1] not in ("i32", "i64"):
                return None
            column = self.columns.get(json.dumps(table[0]), {}).get(number(term.args[1]))
            return (["cell", table[0], index[0], column[0]], column[1]) if column else None
        if term.name == "Bits_3a_extend" and [number(a) for a in term.args[:2]] == [31, 32]:
            inner = self.value(term.args[2])
            return (["widen", inner[0]], "i64") if inner and inner[1] == "i32" else None
        if term.name == "Bits_3a_single" and number(term.args[0]) is not None:
            inner = self.value(term.args[1])
            if inner and inner[1] in ("i32", "i64", "word"):
                return ["mask", 64 if inner[1] != "i32" else 32, inner[0], 1 << number(term.args[0])], "word"
        if term.name == "Bits_3a_masked" and number(term.args[0]) in (8, 16, 32, 64):
            left, right = map(self.value, term.args[1:])
            if left and right:
                return ["mask", number(term.args[0]), left[0], right[0]], "word"
        if term.name == "Bits_3a_low" and number(term.args[0]) == 64:
            return self.value(term.args[1])
        if term.name in ("Semantics_3a_sum", "Semantics_3a_difference") and number(term.args[0]) == 64:
            left, right = map(self.value, term.args[1:])
            sign = "i64.add" if term.name == "Semantics_3a_sum" else "i64.sub"
            if left and right and {left[1], right[1]} <= {"i64", "literal"}:
                return [sign, left[0], right[0]], "i64"
        if term.name == "Semantics_3a_multiply" and number(term.args[0]) == 64:
            return self.scaled("i64.mul", *term.args[1:])
        if term.name == "Semantics_3a_bound__result" and number(term.args[1]) == 64:
            return self.from_boundary({"Plus": "i64.add", "Minus": "i64.sub"}, term.args[0], *term.args[2:])
        return None

    def scaled(self, op, a, b):
        """A product with a constant power of two, given by its exponent."""
        factor = self.value(a)
        if factor and factor[1] == "i64" and b.name == "Semantics_3a_factor" and b.args[0] == a:
            return [op, factor[0], 1 << number(b.args[1])], "i64"
        return None

    def from_boundary(self, names, op, sign, bits, right):
        """A sum or difference with the largest or smallest number of a width as its left side."""
        other = self.value(right)
        if not other or other[1] != "i64":
            return None
        limit = 1 << number(bits)
        return [names[op.name.rpartition("_")[2]], -limit if sign == Term(".True") else limit - 1, other[0]], "i64"

    def test(self, pivot, cases):
        """A condition that holds exactly when the test has one of these outcomes."""
        cases = tuple(sorted(cases))
        if pivot in self.known:
            return self.known[pivot][0] if cases == ("True",) else ["!", self.known[pivot][0]]
        sides = [self.value(a) for a in pivot.args[-2:]]
        found = None
        if pivot.name in ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32"):
            a, b = pivot.args
            if a == Term("Bits_3a_extend", (Term("#", (31,)), Term("#", (32,)), Term("Bits_3a_low", (Term("#", (32,)), b)))):
                if sides[1] and sides[1][1] == "i64" and cases in (("EQ",), ("GT", "LT")):
                    found = ["fits-i32", sides[1][0]]
                    return found if cases == ("EQ",) else ["!", found]
                return None
            if not all(sides):
                return None
            (left, kind), (right, other) = sides
            if (kind, other) == ("bit", "literal"):
                # A bool is stored as 0 or 1.
                return {("EQ",): ["!", left], ("GT",): left, ("GT", "LT"): left}.get(cases) if right == 0 else None
            if pivot.name == "Nat.cmp":
                return [COMPARISONS[cases], left, right]
            if other == "literal" and right == 0 and kind != "literal":
                if cases == ("LT",):
                    return ["negative", left]
                if cases == ("EQ", "GT"):
                    return ["!", ["negative", left]]
            op = COMPARISONS[cases]
            if op not in ("==", "!=") and not {kind, other} <= {"i32", "i64", "literal"}:
                return None
            return [op if op in ("==", "!=") else "signed" + op, left, right]
        if pivot.name == "Semantics_3a_safe" and all(sides) and number(pivot.args[1]) == 63:
            op = {".Semantics_3a_Plus": "add-safe", ".Semantics_3a_Minus": "sub-safe"}.get(pivot.args[0].name)
            found = op and [op, sides[0][0], sides[1][0]]
        elif pivot.name == "Signed_3a_high" and number(pivot.args[0]) == 63 and sides[1] and sides[1][1] == "i64":
            found = ["negative", sides[1][0]]
        elif pivot.name == "Bits_3a_matches" and sides[1] and sides[1][1] == "i32":
            word = expanded(pivot.args[0])
            if word is not None and word >= 1 << 31:
                found = ["==", sides[1][0], ["i32", word - (1 << 32)]]
        elif pivot.name == "Semantics_3a_product__fits__at" and number(pivot.args[0]) == 31 and all(sides):
            if all(kind == "i32" for _, kind in sides):
                found = ["defined", ["i32.mul", sides[0][0], sides[1][0]]]
        elif pivot.name == "Semantics_3a_product__fits":
            found = self.scaled("mul-safe", *pivot.args)
        elif pivot.name == "Semantics_3a_bound__safe" and number(pivot.args[1]) == 63:
            found = self.from_boundary({"Plus": "add-safe", "Minus": "sub-safe"}, pivot.args[0], *pivot.args[2:])
        found = found[0] if isinstance(found, tuple) else found
        return found and (found if cases == ("True",) else negated(found))


OPERATIONS = {
    "Nat.add": lambda a, b: (["+", a[0], b[0]], "word"),
}


class Paths(Search):
    """The tests on the way to a fault, shared between equal remainders."""

    def __init__(self, book, params, remember):
        super().__init__(book, params, "condition", remember=remember)
        self.found, self.open, self.budget = {}, [], 4000

    def implied(self, test):
        """The outcome that earlier tests of the same number leave."""
        if test in self.decided:
            return self.decided[test]
        a, b = test.args
        if a == b:
            return "EQ"
        if test.name != "Nat.cmp":
            other = Term("Signed_3a_compare32", (a.args[2], b)) if a.name == "Bits_3a_extend" and test.name == "Signed_3a_compare" else None
            return self.decided.get(other) if b == ZERO else None
        if b == ZERO:
            return "GT" if self.implied(Term("Signed_3a_compare", test.args)) == "GT" else None
        if self.implied(Term("Signed_3a_compare", (a, ZERO))) in ("EQ", "GT") and b.name in LENGTHS:
            return self.decided.get(Term("Signed_3a_compare", test.args))
        return None

    def follow(self, value):
        if value.name == GOOD:
            return True
        if value.name == FAULT:
            return False
        inside = dict.fromkeys(terms(value))
        for test in inside:
            if test.name in ORDERS and (outcome := self.implied(test)):
                return self.follow(self.simplify(replace(value, test, Term("." + outcome))))
        # Earlier tests still matter for a number that comes back.
        key = value, frozenset((t, c) for t, c in self.decided.items() if t.name in ORDERS and t.args[0] in inside)
        if key in self.found:
            return self.found[key]
        self.budget -= 1
        if self.budget < 0 or value in self.open:
            raise Unsupported("too many paths for an entry condition")
        aligned = self.byte_read((value,)) or self.row_edit((value,))
        if aligned:
            result = self.follow(self.simplify(replace(value, *aligned[:2])))
        else:
            pivot, _, cases = self.pivot((value,))
            self.open.append(value)
            self.path.append(pivot.pretty()[:160])
            parts = []
            for case in cases:
                self.decided[pivot] = case
                parts.append((case, self.follow(self.simplify(replace(value, pivot, Term("." + case))))))
                del self.decided[pivot]
            parts = tuple(parts)
            self.path.pop()
            self.open.pop()
            first = parts[0][1]
            result = first if all(p is first or p == first for _, p in parts) else (pivot, parts)
        self.found[key] = result
        return result


class Condition:
    def __init__(self, names):
        self.names, self.memo, self.dropped = names, {}, []

    def spell(self, tree):
        if isinstance(tree, bool):
            return tree
        if id(tree) not in self.memo:
            self.memo[id(tree)] = self.spelled(*tree)
        return self.memo[id(tree)]

    def spelled(self, pivot, parts):
        groups = []
        for case, part in parts:
            for cases, other in groups:
                if other is part or other == part:
                    cases.append(case)
                    break
            else:
                groups.append(([case], part))
        outcomes = [c for c, _ in parts]
        lost = [c for cases, part in groups if part is False for c in cases]
        result = True
        if lost:
            result = self.names.test(pivot, [c for c in outcomes if c not in lost])
            if result is None:
                self.dropped.append(pivot.pretty())
                return False
        for cases, part in groups:
            if isinstance(part, bool):
                continue
            # A lost outcome no longer matters behind the first test.
            rest = [c for c in outcomes if c not in cases and c not in lost]
            inner = self.spell(part)
            if rest:
                tests = [self.names.test(pivot, x) for x in ([*rest, *lost], rest)]
                if tests[0] is None:
                    # A condition can't say this test, so require the rest always.
                    self.dropped.append(pivot.pretty())
                else:
                    inner = either(min(tests, key=lambda x: len(json.dumps(x))), inner)
            result = both(result, inner)
        if len(json.dumps(result)) > SIZE:
            raise Unsupported("the entry condition is too long")
        return result


def negated(test):
    return ["!=", *test[1:]] if test[0] == "==" else ["!", test]


def opposite(a, b):
    """Whether one of the two always holds, as far as their spelling shows it."""
    if a == negated(b) or b == negated(a):
        return True
    # A length is never negative, so both orders read it as the same number.
    return any(x[0] == "signed<=" and x[2] == 0 and x[1][0] == "len" and y == ["<", 0, x[1]]
               for x, y in ((a, b), (b, a)) if isinstance(x[1], list))


def alternatives(test):
    return [test] if test[0] != "||" else [part for side in test[1:] for part in alternatives(side)]


def either(a, b):
    if a is True or b is True:
        return True
    if a and b and any(opposite(x, y) for x in alternatives(a) for y in alternatives(b)):
        return True
    return b if a is False else a if b is False else ["||", a, b]


def both(a, b):
    if a is False or b is False:
        return False
    return b if a is True else a if b is True or a == b else ["&&", a, b]


def find(bend, run, source, capture, rules=()):
    """The condition for a captured function, given the conditions of its callees.

    Returns the condition and the tests that it leaves out.
    """
    modules = capture.modules()
    if rules:
        evidence = json.loads(json.dumps(capture.evidence))
        modules["Requires.bend"] = parse_contracts(json.dumps(list(rules)).encode(), evidence).program()
    book = inspect(bend, run, source, modules, None)
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    env = book.invoke("Capture_3a_inputs", tuple(map(abstract, params)))
    tree = book.invoke("Capture_3a_tree", ())
    if rules:
        tree = book.invoke("Contracts_3a_enforce", (tree, book.invoke("Requires_3a_rules", ())))
    book.sequential = True
    book.fuel, book.nodes = 10 * book.fuel, 10 * book.nodes
    value = book.quote(book.invoke("Goose_3a_eval", (tree, env, wrap("Semantics_3a_Exact"))))
    writer = Condition(Names(capture, book.quote(env)))
    paths = Paths(book, params, False)
    result = writer.spell(paths.follow(paths.simplify(value)))
    if result is False:
        missing = "; ".join(sorted(set(writer.dropped))[:4])
        raise Unsupported("no condition can say when it cannot fail" + (f": {missing}" if missing else ""))
    return result, writer.dropped
