"""Prove that a caller with loops meets the conditions of the functions it calls.

The checked program is the source program with `choose(P, call, Fault{})` in
place of each call, for the condition P of the called function. Two proofs
give the equality of both programs. In the first one the loops run in step
with those of the caller's own condition: it shows a value that only asks the
conditions, in the order of the evaluation. In the second one no loop runs:
if that value is there, then the conditions hold and the programs agree.
"""

from proof_paths import replace, terms
from proof_recursion import Search, call, var
from proof_terms import Term, Unsupported

FAULT, TRUE = Term(".Semantics_3a_Fault"), Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (Term(".True"),)),))
DECIDE = "decide"
# The constructors of an atom with the types of their arguments.
ATOMS = {"Bit": ["Bool"], "Word": ["Nat"], "Limit": ["Bool", "Nat"], "Power": ["Nat"], "Flags": ["List<&2,Bool>"],
         "Int": ["Nat", "Nat"], "Float": ["Nat", "Nat"], "View": ["Nat", "Nat", "List<&2,Nat>"], "Pair": ["S.Atom", "S.Atom"],
         "Buffer": ["List<&2,Nat>", "List<&2,Nat>"], "Table": ["List<&2,List<&2,Nat>>"], "Row": ["List<&2,Nat>"],
         "PendingRow": ["List<&2,S.Cell>"], "EmptyRecord": [], "Field": ["Nat", "S.Atom", "S.Atom"]}

DEFINITIONS = """
def reached(v: S.Value) -> Bool:
  match v:
    case S.Good{_}: True{}
    case S.Fault{}: False{}

def decide(b: Bool, x: S.Value, y: S.Value) -> S.Value:
  match b:
    case True{}: x
    case False{}: y
"""

LEMMAS = DEFINITIONS + """
def decided(+b: Bool, +x: S.Value, +y: S.Value, on: Rec.Yes(b), same: {decide(b,x,y) == y : S.Value}) -> {x == y : S.Value}:
  match b:
    case True{}: same
    case False{}: Empty.absurd({x == y : S.Value},Rec.never(on))

def asked(+b: Bool, +e: Bool, on: Rec.Yes(e), ok: Rec.Yes(Rec.unless(b,Bool.not(e)))) -> Rec.Yes(b):
  match b e:
    case True{} _: {==}
    case False{} True{}: Empty.absurd(Rec.Yes(False{}),Rec.never(ok))
    case False{} False{}: Empty.absurd(Rec.Yes(False{}),Rec.never(on))
"""


# A caller and the function it calls may rely on the same scan. Each
# obligation starts with the original fuel, even when both scans run.
NESTED = """
def asks_both(+guard: S.Value, +next: S.Value, +off: Bool,
              first: {Rec.unless(reached(S.choose(guard,S.bit(True{}),S.Fault{})),off) == True{} : Bool},
              second: {Rec.unless(reached(next),off) == True{} : Bool}) ->
  {Rec.unless(reached(S.choose(guard,next,S.Fault{})),off) == True{} : Bool}:
  match guard:
    case S.Good{S.Bit{True{}}}: second
    case S.Good{S.Bit{False{}}}: first
    case S.Fault{}: first
""" + "".join(f"    case S.Good{{S.{key}{{{','.join('_' for _ in types)}}}}}: first\n"
              for key, types in ATOMS.items() if key != "Bit")


def nested(search, guarded, off):
    """Prove the outer condition and the remaining conditions under the same entry guard."""
    query, answer, fault = guarded.args
    first = Term(guarded.name, (query, TRUE, fault))

    def accepted(term):
        goal = Term("Recursion_3a_unless", (Term("reached", (term,)), off))
        return search.prove(search.simplify(goal), Term(".True"))

    proof, rest = accepted(first), accepted(answer)
    show = search.text.show
    return call("asks_both", show(query), show(answer), show(off), proof, rest)


def is_guard(term):
    return term.name == "Semantics_3a_choose" and term.args[2] == FAULT


def guarded(term):
    """Whether a condition is asked in a term, also in what a value is bound to."""
    return any(is_guard(t) or t.name == "function" and guarded(t.args[1]) for t in terms(term))


def questions(checked):
    """A value that is there only if every condition holds, asked in the order of the evaluation."""
    if any(t.name == ".Goose_3a_Abort" for t in terms(checked)):
        raise Unsupported("a call with a condition inside a loop needs a manual proof")
    known = {}

    def plain(term):
        """The term without the conditions that were asked before."""
        if term in known:
            return known[term]
        if term.name == "#" or not term.args:
            return term
        return Term(term.name, tuple(map(plain, term.args)))

    def ask(term):
        term = plain(term)
        if not guarded(term):
            return None
        if is_guard(term):
            condition, value, _ = term.args
            after = ask(value) or TRUE
            known[term] = plain(value)
            return Term(term.name, (condition, after, FAULT))
        if term.name == "Semantics_3a_choose":
            first = ask(term.args[0])
            before = dict(known)
            arms = []
            for arm in term.args[1:]:
                known.clear()
                known.update(before)
                arms.append(ask(arm) or TRUE)
            known.clear()
            known.update(before)
            rest = Term(term.name, (plain(term.args[0]), *arms))
            return Term("Semantics_3a_seq", (first, rest)) if first and arms != [TRUE, TRUE] else first or rest
        if term.name == "Semantics_3a_chain" and guarded(term.args[1]):
            first = ask(term.args[0])
            before = dict(known)
            name, body = term.args[1].args
            rest = Term(term.name, (plain(term.args[0]), Term("function", (name, ask(body)))))
            known.clear()
            known.update(before)
            return Term("Semantics_3a_seq", (first, rest)) if first else rest
        found = None
        for i, part in enumerate(term.args):
            more = ask(part)
            if term.name == "Semantics_3a_seq" and i == 1 and not found:
                # What comes later can depend on the first value.
                return more and Term(term.name, (plain(term.args[0]), more))
            if more:
                found = Term("Semantics_3a_seq", (found, more)) if found else more
        return found

    return ask(checked) or TRUE


class Closed(Search):
    """Compare two programs that wait for the same loops, with the result of each loop as a variable."""

    LONGEST = 12_000_000

    def step(self, left, right):
        for side in self.difference(left, right):
            chain = self.chain(side)
            last = chain[-1]
            if last.name in ("Semantics_3a_acyclic", "Semantics_3a_ready"):
                return self.split(left, right, last, "Bool", (".True", ".False"))
            if last.name == "Goose_3a_descend":
                run = next(t for t in reversed(chain) if t.name == "Goose_3a_execute")
                return self.cases(left, right, run, "S.Value")
            if last.name.startswith("$") and self.params.get(last.name[1:]) == "G.Expr":
                run = next(t for t in reversed(chain) if t.name == "Goose_3a_execute")
                return self.cases(left, right, run, "S.Value")
            if last.name.startswith("$") and self.params.get(last.name[1:]) in ("S.Value", "S.Atom"):
                return self.cases(left, right, last, self.params[last.name[1:]])
        return super().step(left, right)

    def is_test(self, term):
        return super().is_test(term) or term.name in ("Semantics_3a_acyclic", "Semantics_3a_ready")

    def cases(self, left, right, value, kind):
        for side in (left, right):
            self.text.count(side)
        goal = self.goal(*(replace(side, value, var("test")) for side in (left, right)))
        shapes = {"Fault": [], "Good": ["S.Atom"]} if kind == "S.Value" else ATOMS
        body = "  match test:\n"
        for shape, types in shapes.items():
            names = []
            for ty in types:
                names.append(f"v{self.fresh}")
                self.params[names[-1]] = ty
                self.fresh += 1
            case = Term(f".Semantics_3a_{shape}", tuple(map(var, names)))
            self.path.append(f"a loop gives {shape};")
            proof = self.prove(*(self.simplify(replace(side, value, case)) for side in (left, right)))
            self.path.pop()
            body += f"    case S.{shape}{{{','.join('+' + n for n in names)}}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), f"+test: {kind}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(value))


def compare(plan, params, wanted, checked, plain, name="closed", *, nested=False):
    """Prove `decide(present(wanted), checked, plain) == plain`."""
    search = Closed(plan, params, name)
    if nested:
        # A check with several open loops repeats both the receiver and
        # its environment at every branch. Name those terms before joining.
        search.text.lighten()
        search.text.LONG = 188
        search.text.heavy = {
            **search.text.heavy, "Goose_3a_execute": "S.Value", "Semantics_3a_chain": "S.Value",
            "Semantics_3a_apply:pair": "S.Value", "Semantics_3a_member": "S.Value",
            ".Semantics_3a_Field": "S.Atom", "Semantics_3a_stage": "S.Value",
            "Goose_3a_descend": "G.Expr", "Goose_3a_walk": "G.Expr",
        }
    present = Term("reached", (wanted,))
    whole = Term(DECIDE, (present, checked, plain))
    left, right = plan.normal(whole), plan.normal(plain)
    proof = search.prove(left, right)
    show = search.text.show
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    law = f"def {name}({formal}) ->\n  {{{show(whole)} == {show(plain)} : S.Value}}:\n  {proof}\n"
    return "\n\n".join([*search.text.definitions, *search.helpers, law])
