"""Propose proofs for table queries and signed arithmetic by splitting open branch tests.

Each helper abstracts a single comparison (or flag) simultaneously in the
remaining goals. Its cases are justified by conversion or by smaller helpers.
BendTT still checks totality, call conditions, the requested result and
target agreement against the actual interpreters.
"""

import re
import shutil
import sys
import tempfile
from itertools import product
from pathlib import Path
from threading import Lock

import proof_search
from proof_terms import Book, Neutral, Term, Unsupported, wrap


_reduction_lock = Lock()


def terms(t):
    yield t
    if t.name != "#":
        for a in t.args:
            yield from terms(a)


def replace(t, pivot, value):
    if t == pivot:
        return value
    if not t.args or t.name == "#":
        return t
    return Term(t.name, tuple(replace(a, pivot, value) for a in t.args))


def full_width(t):
    """Drop a truncation to the width that a literal's bits already have.

    Source and machine then test a parameter against the same term. Both
    sides are closed, so the kernel sees them as equal.
    """
    if not t.args or t.name == "#":
        return t
    t = Term(t.name, tuple(map(full_width, t.args)))
    if t.name == "Bits_3a_truncate" and t.args[1].name == "Bits_3a_expand" and t.args[0] == t.args[1].args[1]:
        return t.args[1]
    return t


def abstract(prefix):
    return Term("$" + prefix)


class Search:
    def __init__(self, book, params, prefix, predicate=False):
        self.used_guards = set()
        self.predicate = predicate
        self.size = 0
        self.book = book
        self.params = params
        self.prefix = prefix
        self.helpers = []
        self.memo = {}
        self.reduced = {}
        self.active = set()
        self.uses = {}
        self.shared = {}
        self.definitions = []

    def count(self, term):
        """Detect shared subtrees. Count children once per distinct parent."""
        if term.name == "#" or not term.args:
            return
        if term in self.uses:
            self.uses[term] = 2
            return
        self.uses[term] = 1
        for child in term.args:
            self.count(child)

    def abbreviate(self, term):
        if term not in self.shared:
            self.shared[term] = self.abbreviated(term)
        return self.shared[term]

    def abbreviated(self, term):
        # Only share expressions with a known type and no local branch
        # variables. The kernel unfolds each definition at its use sites.
        if not term.args or term.name == "#":
            return term
        compact = Term(term.name, tuple(self.abbreviate(x) for x in term.args))
        if self.uses.get(term) != 2:
            return compact
        result = {
            "Semantics_3a_cell": "Nat",
            "Bits_3a_extend": "Nat",
            "Nat.cmp": "Cmp",
            "Cmp.is__eq": "Bool",
            "Cmp.is__ne": "Bool",
            "Signed_3a_compare": "Cmp",
            "Signed_3a_compare32": "Cmp",
            ".Semantics_3a_Good": "S.Value",
            "Semantics_3a_apply:column": "S.Value",
            "Semantics_3a_choose": "S.Value",
            "Semantics_3a_within": "S.Value",
            "Semantics_3a_binary": "S.Value",
            "Semantics_3a_binary__with": "S.Value",
            "Semantics_3a_seq": "S.Value",
        }.get(term.name)
        if result is None:
            return compact
        text = compact.pretty()
        if len(text) < 70:
            return compact
        names = {a.name[1:] for a in terms(compact) if a.name.startswith("$")}
        if not names.issubset(self.params):
            return compact
        args = [p for p in self.params if p in names]
        params = ", ".join(f"+{p}: {self.params[p]}" for p in args)
        name = f"{self.prefix}Expr{len(self.definitions)}"
        definition = f"def {name}({params}) -> {result}:\n  {text}"
        self.definitions.append(definition)
        self.size += len(definition)
        return Term(name, tuple(map(abstract, args)))

    def render(self, term):
        return self.abbreviate(term).pretty()

    def simplify(self, t):
        if t not in self.reduced:
            self.reduced[t] = full_width(self.book.quote(self.book.unquote(t)))
        return self.reduced[t]

    def pivot(self, data):
        # A Boolean comparison can guard many later reads. Splitting on
        # its result once avoids redoing the same paths for both pairs
        # that make it true. In postconditions and Wasm the corresponding
        # test can use the complementary comparison or an if-expression.
        # A constant divisor rules out overflow independently of the
        # dividend. Resolve that guard before comparing the quotient
        # on one side while the other side still waits on the guard.
        if "unsigned" in self.used_guards:
            for t in terms(data[1]):
                if (t.name == "Bool.and" and t.args[1] == Term(".False")
                        and t.args[0].name == "Semantics_3a_negative__equal"):
                    return t.args[0], "Bool", ["True", "False"]
        if self.prefix in ("total", "calls"):
            for arg in data:
                for t in terms(arg):
                    if t.name == "Bool.pick" and t.args[0] == Term("Bool"):
                        return t, "Bool", ["True", "False"]
        for arg in data:
            for t in terms(arg):
                if t.name in ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32"):
                    return t, "Cmp", ["LT", "EQ", "GT"]
                if t.name in (
                    "Bits_3a_test",
                    "Bits_3a_matches",
                    "Signed_3a_high",
                    "Semantics_3a_safe",
                    "Semantics_3a_product__fits",
                    "Semantics_3a_negative__equal",
                    "Semantics_3a_bound__safe",
                ) or (t.name.startswith("$") and self.params[t.name[1:]] == "Bool"):
                    return t, "Bool", ["True", "False"]
        raise Unsupported(
            "could not prove the remaining branch " + str([x.pretty()[:225] for x in data])
        )

    def compared_flags(self, data):
        if self.prefix != "post":
            return None
        # The contract spells a Boolean equality as an if-expression.
        # Case-analyse the two actual operands together so either polarity
        # in the body can be compared to that independent definition.
        for arg in data:
            for t in terms(arg):
                if t.name != "Bool.pick" or t.args[0] != Term("Bool"):
                    continue
                _, a, yes, no = t.args
                b, other = (yes, no) if yes.name.startswith("$") else (no, yes)
                if (a != b and other == Term("Bool.not", (b,))
                        and all(x.name.startswith("$") and self.params[x.name[1:]] == "Bool" for x in (a, b))):
                    return a, b
        return None

    def flag_cases(self, data, pair, args):
        # The function arguments already bind the two flags.
        names = [x.name[1:] for x in pair]
        remaining = [a for a in args if a not in names]
        params = ", ".join(f"+{a}: {self.params[a]}" for a in [*remaining, *names])
        body = []
        goal = self.statement([self.render(x) for x in data])
        for a, b in product((".True", ".False"), repeat=2):
            branch = tuple(self.simplify(replace(replace(x, pair[0], Term(a)), pair[1], Term(b))) for x in data)
            proof = self.prove(*branch)
            body.append(f"    case {a[1:]}{{}} {b[1:]}{{}}:\n      {proof}")
        fn = self.prefix + str(len(self.helpers))
        self.helpers.append(
            f"def {fn}({params}) ->\n  {goal}:\n  match {' '.join(names)}:\n" + "\n".join(body)
        )
        return f"{fn}({', '.join([*remaining, *names])})"

    def bounds(self, data, pivot):
        # The lower comparison can take place before sign extension.
        # Require the *same* widened index in the upper and row checks.
        if pivot.name not in ("Signed_3a_compare", "Signed_3a_compare32"):
            return None
        index, zero = pivot.args
        if zero != Term("#", (0,)):
            return None
        wide = pivot.name.endswith("32")
        key = Term("Bits_3a_extend", (Term("#", (31,)), Term("#", (32,)), index)) if wide else index
        seen = dict.fromkeys(t for x in data for t in terms(x))
        for upper in seen:
            if upper.name != "Signed_3a_compare" or upper.args[0] != key:
                continue
            size = upper.args[1]
            inside = Term("Cmp.is__lt", (Term("Nat.cmp", (key, size)),))
            if inside in seen:
                lemma = "D.covered" if wide else "H.covered"
                self.used_guards.add(lemma)
                return (inside, pivot, upper), f"{lemma}({index.pretty()}, {size.pretty()})"
        return None

    def linked_zero(self, data, pivot):
        # A caller checks an i32 before passing it to a callee that
        # checks the widened i64. Independent splits admit inconsistent
        # signs, including an impossible out-of-range table access.
        zero = Term("#", (0,))
        if pivot.name not in ("Signed_3a_compare", "Signed_3a_compare32") or pivot.args[1] != zero:
            return None
        field = pivot.args[0]
        widths = (Term("#", (31,)), Term("#", (32,)))
        if pivot.name == "Signed_3a_compare":
            if field.name != "Bits_3a_extend" or field.args[:2] != widths:
                return None
            field = field.args[2]
        narrow = Term("Signed_3a_compare32", (field, zero))
        wide = Term("Signed_3a_compare", (Term("Bits_3a_extend", (*widths, field)), zero))
        other = wide if pivot == narrow else narrow
        if any(other == t for x in data for t in terms(x)):
            self.used_guards.add("D.zero")
            return wide, narrow, f"D.zero({field.pretty()})"
        return None

    def byte_read(self, data):
        # Expose the size test before splitting a guard that might use
        # the same index. The load itself never asserts that it succeeds.
        for expression in data:
            for term in terms(expression):
                if term.name not in ("Semantics_3a_fetch", "Wasm_3a_byte"):
                    continue
                self.used_guards.add("byte")
                xs, index = term.args
                cell = Term("Semantics_3a_cell", (xs, index))
                args = f"{xs.pretty()}, {index.pretty()}"
                if term.name == "Wasm_3a_byte":
                    return term, cell, f"Y.value({args})"
                size = Term("Semantics_3a_count", (xs,))
                test = Term("Cmp.is__lt", (Term("Nat.cmp", (index, size)),))
                good = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Word", (cell,)),))
                return term, Term("Semantics_3a_within", (test, good)), f"Y.checked({args})"
        return None

    def covered(self, data, bindings, args, tests, valid):
        # Give each case evidence that a passing signed interval test
        # forces a successful unsigned read. Only two branches are empty.
        def specialize(values):
            result = data
            for key, value in zip(tests, values):
                result = tuple(replace(x, key, value) for x in result)
            return result

        goal = self.statement(
            [self.render(x) for x in specialize(map(abstract, ("inside", "lo", "hi")))]
        )
        cases = []
        orders = ("LT", "EQ", "GT")
        for bit, lo, hi in product(("True", "False"), orders, orders):
            cs = [Term("." + tag) for tag in (bit, lo, hi)]
            branch = tuple(map(self.simplify, specialize(cs)))
            if bit == "False" and lo != "LT" and hi == "LT":
                impossible = self.statement([self.render(x) for x in branch])
                result = f"Empty.absurd({impossible},valid)"
            else:
                result = self.prove(*branch)
            pattern = " ".join(c.pretty() for c in cs)
            cases.append(f"    case {pattern}:\n      {result}")
        name = self.prefix + str(len(self.helpers))
        self.helpers.append(
            f"def {name}({bindings}+inside: Bool, +lo: Cmp, +hi: Cmp, valid: H.Covered(inside,lo,hi)) ->\n"
            f"  {goal}:\n  match inside lo hi:\n" + "\n".join(cases)
        )
        return name + "(" + ", ".join([*args, *(t.pretty() for t in tests), valid]) + ")"

    def statement(self, goal):
        left = goal[0]
        if len(goal) == 2:
            return f"{{{left} == {goal[1]} : S.Value}}"
        if self.predicate:
            return f"(&a:Bool -> {{S.predicate({left}) == Some{{a}} : Maybe<&2,Bool>}})"
        return f"(&a:S.Atom -> {{{left} == S.Good{{a}} : S.Value}})"

    def product_limit(self, actual, desired):
        # The optimizer's sign split is a complete implementation of
        # mul-safe. Propose the arithmetic theorem only for that result,
        # with these exact low-word arguments. Bend checks conversion
        # against the whole body including the four divisions.
        if self.prefix != "post" or not any(t.name == "Semantics_3a_endpoint__quotient"
                                             for t in terms(actual)):
            return None
        if desired.name != ".Semantics_3a_Good" or desired.args[0].name != ".Semantics_3a_Bit":
            return None
        test = desired.args[0].args[0]
        if test.name != "Semantics_3a_product__fits":
            return None
        if not all(t.name == "Bits_3a_low" and t.args[0] == Term("#", (64,)) for t in test.args):
            return None
        self.used_guards.add("product-limit")
        return "Mul.correct(" + ", ".join(t.args[1].pretty() for t in test.args) + ")"

    def decimal(self, data):
        # The digit bound depends on both comparisons. A branch split on
        # the add or cast in isolation invents an impossible fault case.
        # Propose one theorem about the entire guarded expression, including
        # the zero fallback. Bend still checks the exact expression on both
        # sides, the machine guard order and the actual byte conversion.
        if self.prefix not in ("total", "post", "part") or self.predicate:
            return None
        source = data[1] if self.prefix == "part" else data[0]
        if source.name != "Semantics_3a_choose" or source.args[0].name != "Semantics_3a_choose":
            return None
        guards = [t.args for t in terms(source.args[0]) if t.name == "Signed_3a_compare"]
        if len(guards) != 2:
            return None
        (x, lo), (y, hi) = guards
        if x != y or x.name != "Bits_3a_low" or x.args[0] != Term("#", (64,)):
            return None
        if lo.name != "#" or hi.name != "#":
            return None
        body = set(terms(source.args[1]))
        q = Term("Semantics_3a_quotient", (x, Term("#", (10,)))) in body
        r = Term("Semantics_3a_rem__signed", (x, Term("#", (10,)))) in body
        kind = {(0, 10, False, False): "Single", (10, 100, True, False): "Tens",
                (10, 100, False, True): "Units", (10, 100, True, True): "Sum"}.get(
                    (lo.args[0], hi.args[0], q, r))
        if not kind or (kind != "Sum" and Term("#", (48,)) not in body):
            return None
        if kind != "Sum" and not any(t.name in ("Semantics_3a_apply:checked__narrow", "Signed_3a_high")
                                     for t in body):
            return None
        method = {"total": "total", "post": "returns", "part": "execution"}[self.prefix]
        extra = ", m" if self.prefix == "part" else ""
        self.used_guards.add("decimal")
        return f"Digit.{method}(Digit.{kind}{{}}, {x.pretty()}{extra})"

    def unsigned_shortcuts(self, compiled, source):
        # The optimizer uses unsigned instructions below a signed
        # lower-bound check. Keep the low branch unchanged. On the high
        # branch Bend proves the identical quotient or corrected residue.
        rewrites = []
        machine = dict.fromkeys(terms(compiled))
        operations = [t for t in machine if t.name == "Semantics_3a_unsigned__result"]
        if not operations:
            return rewrites
        original = set(terms(source))
        for before in operations:
            residue, x, divisor = before.args
            if divisor.name != "#" or not 1 <= divisor.args[0] <= 255:
                continue
            op = "rem__signed" if residue.name == ".True" else "quotient"
            signed = Term("Semantics_3a_" + op, (x, divisor))
            if signed not in original:
                continue
            bounds = [c for c in machine if c.name == "Signed_3a_compare" and c.args[0] == x
                      and c.args[1].name == "#" and c.args[1].args[0] <= 255]
            if not bounds:
                continue
            guard = min(bounds, key=lambda c: c.args[1].args[0])
            if residue.name == ".True":
                signed = Term("Semantics_3a_adjust", (signed, divisor))
            after = Term("Bool.pick", (Term("Nat"), Term("Cmp.is__lt", (guard,)), before, signed))
            lemma = (f"U.guarded({residue.pretty()}, {x.pretty()}, {divisor.args[0] - 1}n, "
                     f"{guard.args[1].pretty()}, {{==}}, {{==}})")
            rewrites.append((before, after, lemma))
        return rewrites

    def masked_counts(self, data):
        # The signed range test on (cell & 63) always succeeds. Keep
        # the count and its use by each shift visible in the proof.
        for value in data:
            for t in terms(value):
                if t.name != "Signed_3a_high" or t.args[0] != Term("#", (6,)):
                    continue
                mask = t.args[1]
                if (mask.name == "Bits_3a_masked" and mask.args[0] == Term("#", (64,))
                        and mask.args[2] == Term("#", (63,))):
                    yield t, f"Trailing.count({mask.args[1].pretty()})"

    def same_owner(self, data):
        # An error report names the record it was given. Compare that
        # address with itself once, for all paths.
        for t in dict.fromkeys(t for value in data for t in terms(value)):
            if (t.name == "Cmp.is__eq" and t.args[0].name == "Nat.cmp"
                    and t.args[0].args[0] == t.args[0].args[1] and t.args[0].args[0].name.startswith("$")):
                name = t.args[0].args[0].pretty()
                yield t, f"Equal.sym(Bool, Nat.is_eq({name}, {name}), True{{}}, T.equal({name}))"

    def obligation(self, goal, *data):
        try:
            if lemma := self.decimal(data):
                return lemma
            if goal == "L.returns" and (lemma := self.product_limit(*data)):
                return lemma
            steps = []
            if goal == "Target.execution":
                for before, lemma in self.same_owner(data):
                    self.used_guards.add("owner")
                    motive = self.statement([self.render(replace(t, before, abstract("_"))) for t in data])
                    steps.append(f"%{lemma} : {motive}")
                    data = tuple(self.simplify(replace(t, before, Term(".True"))) for t in data)
            while count := next(self.masked_counts(data), None):
                before, lemma = count
                self.used_guards.add("shift")
                motive = self.statement([self.render(replace(t, before, abstract("_"))) for t in data])
                steps.append(f"%{lemma} : {motive}")
                data = tuple(self.simplify(replace(t, before, Term(".False"))) for t in data)
            if goal == "Target.execution":
                for before, after, lemma in self.unsigned_shortcuts(*data):
                    self.used_guards.add("unsigned")
                    motive = self.statement([self.render(replace(t, before, abstract("_"))) for t in data])
                    steps.append(f"%{lemma} : {motive}")
                    data = tuple(self.simplify(replace(t, before, after)) for t in data)
            return "\n  ".join([*steps, self.prove(*data)])
        except Unsupported as error:
            raise Unsupported(f"{goal}: {error}") from error

    def prove(self, *data):
        # A visible Good supplies an existential witness even when its
        # payload is an arbitrary expression in the theorem parameters.
        if len(data) == 1 and data[0].name == ".Semantics_3a_Good":
            answer = data[0].args[0]
            if not self.predicate:
                return f"({answer.pretty()},{{==}})"
            if answer.name == ".Semantics_3a_Bit":
                return f"({answer.args[0].pretty()},{{==}})"
        if data in self.memo:
            return self.memo[data]
        if len(data) == 2 and data[0] == data[1]:
            return "{==}"
        if data in self.active or len(self.active) > 32 or len(self.memo) > 160:
            raise Unsupported("branch budget exhausted")
        self.active.add(data)
        for t in data:
            self.count(t)
        scope = {a.name[1:] for x in data for a in terms(x) if a.name.startswith("$")}
        args = [k for k in self.params if k in scope]
        binders = ", ".join(f"+{k}: {self.params[k]}" for k in args)
        if binders:
            binders += ", "
        coverage = None
        flags = self.compared_flags(data)
        aligned = self.byte_read(data)
        if not flags and not aligned:
            pivot, kind, cases = self.pivot(data)
            coverage = self.bounds(data, pivot) if self.prefix != "part" else None
            aligned = self.linked_zero(data, pivot) if not coverage else None
        if flags:
            value = self.flag_cases(data, flags, args)
        elif coverage:
            value = self.covered(data, binders, args, *coverage)
        elif aligned:
            before, after, lemma = aligned
            goal = self.statement([self.render(x) for x in data])
            motive = self.statement([self.render(replace(x, before, abstract("_"))) for x in data])
            proof = self.prove(*(replace(x, before, after) for x in data))
            name = self.prefix + str(len(self.helpers))
            self.helpers.append(
                f"def {name}({binders.removesuffix(', ')}) ->\n  {goal}:\n"
                f"  %{lemma} : {motive}\n  {proof}"
            )
            value = name + "(" + ", ".join(args) + ")"
        else:
            goal = [self.render(replace(x, pivot, abstract("decision"))) for x in data]
            body = []
            for ctor in cases:
                specialized = tuple(
                    self.simplify(replace(x, pivot, Term("." + ctor))) for x in data
                )
                proof = self.prove(*specialized)
                body.append(f"    case {ctor}{{}}:\n      {proof}")
            name = self.prefix + str(len(self.helpers))
            self.helpers.append(
                f"def {name}({binders}decision: {kind}) ->\n  {self.statement(goal)}:\n  match decision:\n"
                + "\n".join(body)
            )
            value = name + "(" + ", ".join([*args, pivot.pretty()]) + ")"
        self.size += len(self.helpers[-1])
        if self.size > 400_000:
            raise Unsupported("proof generation limit reached")
        self.active.remove(data)
        self.memo[data] = value
        return value


IMPORTS = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Capture.bend as C
"""


def eligible(capture, contracts):
    """Keep the specialized arithmetic lemmas for simple guarded reads."""
    if capture.report is not None:
        return not (contracts and contracts.calls and not contracts.entry)
    if capture.built:
        return not (contracts and contracts.calls)
    if (
        not (capture.tables or capture.arithmetic
             or any("G.CheckedSigned{6n," in d or "G.Ctz64{" in d for d in capture.definitions))
        or not capture.results
        or capture.product
        or capture.reference
        or 12 in capture.parameters
        or (contracts and contracts.calls and not contracts.entry)
    ):
        return False
    # A signed widening after a table lookup must stay inside the
    # successful branch. The simple row lemma assumes an unchanged word.
    types = {n["id"]: n["type_id"] for n in capture.evidence["nodes"]}
    if any(n["kind"] == 45 and n["type_id"] == 5 and types.get(n["left"]) == 4
           for n in capture.evidence["nodes"]):
        return True
    if not proof_search.indexed(capture):
        return True
    root = capture.definitions[-1].split("G.Block{", 1)[1]
    # A single argument does not imply a single row. The same helper
    # may be called on the parent and signed child identifiers.
    linked = contracts and contracts.calls and re.search(r"G.Let\{\d+n, G.Widen32\{G.Member\{", root)
    return contracts and contracts.entry and (root.startswith("G.Let{") or bool(linked))


def inspect(bend, run, source, modules, expected):
    """Ask the ordinary elaborator for the computational terms only."""
    with tempfile.TemporaryDirectory() as temp:
        dest = Path(temp)
        for name in ("Goose", "Semantics", "Bits", "Signed", "Contracts", "Wasm"):
            shutil.copyfile(source / f"{name}.bend", dest / f"{name}.bend")
        (dest / "Capture.bend").write_text(modules["Capture.bend"])
        imports = IMPORTS
        if "Requires.bend" in modules:
            (dest / "Requires.bend").write_text(modules["Requires.bend"])
            imports += "import ./Requires.bend as Requires\n"
        if "Target.bend" in modules:
            # Drop encoding laws and unrecovered proof holes. Use only
            # the emitted instruction bodies and the argument layout.
            # Keep the finite leaves of nested queries and the executable
            # fragments of split encodings, without any byte proofs.
            code = re.findall(
                r"^def (?:(?:code|callee\d+)(?:_(?:first|second|part\d+|rest\d+))?|return\d+|inputs)"
                r"\(.*\n(?:  .*\n)+",
                modules["Target.bend"],
                re.MULTILINE,
            )
            program = (
                "import Base\nimport ./Wasm.bend as W\nimport ./Semantics.bend as S\n\n"
                + "\n".join(code)
            )
            (dest / "Target.bend").write_text(program)
            imports += "import ./Target.bend as Target\n"
        if expected is not None:
            imports += f"\ndef expected() -> G.Expr:\n  {expected}\n"
        (dest / "Inspect.bend").write_text(imports)
        run(bend, "Inspect.bend", "-o", "Inspect.bendtt", cwd=dest)
        return Book((dest / "Inspect.bendtt").read_text())


def execution(book, capture, wasm):
    """Compare the compiled body with the source on every path."""
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = list(params)
    # Execution is unconditional. Even on excluded rows, both
    # machines must agree, including agreement on a fault.
    reporter = wasm.get("report")
    images = [f"image{i}" for i, _ in enumerate(wasm.get("static_views", []))] if reporter is not None else []
    views = [f"ptr{i}" for i, t in enumerate(capture.parameters) if t == 12] if reporter is not None else []
    vs = [*names, *views, *capture.record_pointers, *capture.table_pointers, *images, *(["dest"] if capture.built else [])]
    ps = [*vs, "m"]
    machine = Search(book, {**dict.fromkeys(ps, "Nat"), **params}, "part", predicate=capture.predicate)
    modulus = abstract("m")
    locals_ = book.invoke("Target_3a_inputs", tuple(map(abstract, vs)))
    code = book.invoke("Target_3a_code", ())
    if capture.built:
        compiled = book.invoke("Wasm_3a_run__built", (code, locals_, modulus))
    elif reporter is None:
        compiled = book.invoke("Wasm_3a_run", (code, locals_, modulus))
    else:
        index = book.unquote(Term("#", (reporter,)))
        compiled = book.invoke("Wasm_3a_run__reported", (code, locals_, modulus, index))
    env = book.invoke("Capture_3a_inputs", tuple(map(abstract, names)))
    tree = book.invoke("Capture_3a_tree", ())
    source_value = book.invoke("Goose_3a_eval", (tree, env, wrap("Semantics_3a_Modulo", modulus)))
    term = machine.obligation("Target.execution", book.quote(compiled), book.quote(source_value))
    duplicate = "".join(f"  +{n} = {n}\n" for n in ps)
    start = IMPORTS + "import ./Wasm.bend as W\nimport ./Target.bend as Target\n"
    if "owner" in machine.used_guards:
        start += "import ./Tables.bend as T\n"
    if "shift" in machine.used_guards:
        start += "import ./Trailing.bend as Trailing\n"
    if "decimal" in machine.used_guards:
        start += "import ./DecimalGuard.bend as Digit\n"
    if "unsigned" in machine.used_guards:
        start += "import ./Unsigned.bend as U\n"
    if "D.zero" in machine.used_guards:
        start += "import ./LinkedGuard.bend as D\n"
    if "byte" in machine.used_guards:
        start += "import ./QueryByte.bend as Y\n"
    return (
        "\n\n".join(
            [
                start,
                *machine.definitions,
                *machine.helpers,
                f"def Target.execution({', '.join(ps)}):\n{duplicate}  {term}",
            ]
        )
        + "\n"
    )


def proof(book, capture, contracts, expected, target, supplied_laws=False, wasm=None):
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = list(params)
    args = ", ".join(names)
    entry = contracts and contracts.entry
    imports = (
        IMPORTS
        + """import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./Assume.bend as U
"""
    )
    if any(
        "G.Boundary{False{}, 63n}" in body and "S.BitAnd{64n}" in body
        for body in capture.definitions
    ):
        imports += "import ./Mask.bend as Mask\n"
    if entry:
        imports += "import ./Requires.bend as Requires\nimport ./Query.bend as Q\n"
    binders = ", ".join(names + (["allowed"] if entry else []))
    repeat = "".join(f"  +{n} = {n}\n" for n in names)
    env = book.invoke("Capture_3a_inputs", tuple(map(abstract, names)))
    tree = book.invoke("Capture_3a_tree", ())
    exact = wrap("Semantics_3a_Exact")

    def evaluate(body, policy=exact):
        return book.invoke("Goose_3a_eval", (body, env, policy))

    actual = evaluate(tree)
    if entry:
        guard = evaluate(book.invoke("Requires_3a_entry", ()))
        repeat += f"  +env = C.inputs({args})\n"

    def guarded(result, other):
        if not entry:
            return book.quote(result)
        return book.quote(book.invoke("Semantics_3a_choose", (guard, result, other)))

    condition = "G.eval(Requires.entry(),env,S.Exact{})"
    observed = "G.eval(C.tree(),env,S.Exact{})"
    outside = (
        book.invoke("Semantics_3a_bit", (wrap("False"),))
        if capture.predicate
        else book.invoke("Semantics_3a_word", (wrap("Zero"),))
    )
    total = Search(book, params, "total", capture.predicate)
    result = total.obligation("Safety.total", guarded(actual, outside))
    if entry:
        method = "predicate" if capture.predicate else "value"
        result = f"U.{method}({condition},{observed},allowed,\n    {result})"
    script = [
        imports,
        *total.definitions,
        *total.helpers,
        proof_search.totality(binders, f"{repeat}  {result}", supplied_laws),
    ]
    if entry:
        script.append(proof_search.witness(capture, names, contracts.scope["entry"]["requires"]))
    guards = set(total.used_guards)
    if contracts and contracts.calls:
        # Compare the instrumented tree to the original under exactly
        # the same entry guard. Totality excludes two matching faults.
        script[0] += "import ./Contracts.bend as K\n"
        rules = book.invoke("Requires_3a_rules", ())
        enforced = evaluate(book.invoke("Contracts_3a_enforce", (tree, rules)))
        check = Search(book, params, "calls")
        fault = wrap("Semantics_3a_Fault")
        term = check.obligation("Safety.calls", guarded(enforced, fault), guarded(actual, fault))
        guarded_tree = "G.eval(K.enforce(C.tree(),Requires.rules()),env,S.Exact{})"
        body = f"U.equal({condition},{guarded_tree},{observed},allowed,\n    {term})"
        guards.update(check.used_guards)
        script.extend([*check.definitions, *check.helpers, f"def Safety.calls({binders}):\n{repeat}  {body}"])
    if expected is not None:
        desired = evaluate(book.invoke("expected", ()))
        post = Search(book, params, "post", predicate=capture.predicate)
        fault = wrap("Semantics_3a_Fault")
        term = post.obligation("L.returns", guarded(actual, fault), guarded(desired, fault))
        if entry:
            method = "same_bit" if capture.predicate else "equal"
            term = f"U.{method}({condition},{observed},G.eval(L.expected(),env,S.Exact{{}}),allowed,\n    {term})"
        elif capture.predicate:
            term = f"same({observed},G.eval(L.expected(),env,S.Exact{{}}),{term})"
            repeat += f"  +env = C.inputs({args})\n"
            script.append("""def same(+x: S.Value,+y: S.Value, proof: {x == y : S.Value}) ->
  {S.predicate(x) == S.predicate(y) : Maybe<&2,Bool>}:
  %proof : {S.predicate(x) == S.predicate(_) : Maybe<&2,Bool>}
  {==}""")
        guards.update(post.used_guards)
        script.extend(
            [*post.definitions, *post.helpers, f"def L.returns({binders}):\n{repeat}  {term}"]
        )
    if guards:
        script[0] += "import ./Guard.bend as H\n"
    if "decimal" in guards:
        script[0] += "import ./DecimalGuard.bend as Digit\n"
    if "product-limit" in guards:
        script[0] += "import ./MulLimit.bend as Mul\n"
    if "shift" in guards:
        script[0] += "import ./Trailing.bend as Trailing\n"
    if "D.covered" in guards or "D.zero" in guards:
        script[0] += "import ./LinkedGuard.bend as D\n"
    if "byte" in guards:
        script[0] += "import ./QueryByte.bend as Y\n"
    backend = execution(book, capture, wasm) if target else None
    return "\n\n".join(script) + "\n", backend


def propose(bend, run, source, modules, capture, contracts, expected, supplied_laws=False, wasm=None):
    book = inspect(bend, run, source, modules, expected)
    return bounded(lambda: proof(book, capture, contracts, expected, "Target.bend" in modules, supplied_laws, wasm))


def backend(bend, run, source, modules, capture, wasm):
    """Propose the target agreement alone, beside a manual proof of the source laws."""
    book = inspect(bend, run, source, modules, None)
    return bounded(lambda: execution(book, capture, wasm))


def bounded(search):
    # BendTT represents naturals and lists as nested constructor pairs, so an
    # offset of a few thousand bytes in a record takes as many frames.
    # The recursion limit is shared by all threads. Keep another search
    # from restoring it during reduction. Bend and BendTT run outside
    # this section and can check different functions concurrently.
    with _reduction_lock:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 40000))
            return search()
        except RecursionError as exc:
            raise Unsupported("branch search reached the recursion limit") from exc
        except (IndexError, KeyError, StopIteration, Neutral) as exc:
            raise Unsupported("branch search could not reduce the exported program") from exc
        finally:
            sys.setrecursionlimit(limit)
