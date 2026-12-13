"""Generate candidate proofs. Every result must pass the ordinary kernel checks."""


from itertools import product


def laws(safety, capture, contracts, expected):
    # Reuse the exact quantified totality goal, including its precondition.
    goal = safety.split("\nlaw satisfiable:")[0].split("\nlaw calls:")[0]
    goal = goal.replace("law total:", "law defined:")
    if expected is None:
        return goal
    if not contracts:
        goal = "import ./Goose.bend as G\nimport ./Capture.bend as C\n" + goal
    context = goal.split("law defined:\n")[1].split("  (&answer:")[0]
    args = ", ".join(f"p{i}" for i in range(len(capture.parameters)))
    observed = f"G.eval(expected(), C.inputs({args}), S.Exact{{}})"
    if capture.predicate:
        observed = f"S.predicate({observed})"
    result = "Maybe<&2, Bool>" if capture.predicate else "S.Value"
    return goal + f"""
def expected() -> G.Expr:
  {expected}

law returns:
{context}  {{Model.run({args}) == {observed} : {result}}}
"""


def literals(expr):
    if type(expr) is int:
        yield expr
    if isinstance(expr, list):
        for arg in expr[1:]:
            yield from literals(arg)


def return_proof(capture, names, expected):
    # Compute small closed branches and leave an open successor tail.
    # Large constants need no enumeration when conversion suffices.
    if capture.parameters in ([6], [5], [9], [4], [7], [8]):
        bound = 1 + max((*literals(expected), *(n["integer"] for n in capture.evidence["nodes"]
                        if n["kind"] == 12 and 0 <= n["integer"] <= 255)), default=-1)
        if bound > 0:
            cases = "".join(f"    case {i}n:\n      {{==}}\n" for i in range(bound))
            return f"  match p0:\n{cases}    case {bound}n+tail:\n      {{==}}"
    flags = [name for name, ty in zip(names, capture.parameters) if ty == 1]
    if 0 < len(flags) <= 6:
        body = "  match " + " ".join(flags) + ":\n"
        return body + "\n".join(f"    case {' '.join(pattern)}:\n      {{==}}"
                                for pattern in product(("True{}", "False{}"), repeat=len(flags)))
    return "  {==}"


def script(capture, contracts, expected):
    names = [f"p{i}" for i in range(len(capture.parameters))]
    entry = contracts and contracts.entry
    args = ", ".join(names)
    binders = ", ".join(names + (["allowed"] if entry else []))
    decision, proof = ("test", "predicate") if capture.predicate else ("tree", "result")
    text = f"""import Base
import ./Auto.bend as A
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L

def L.defined({binders}):
  A.{proof}(A.{decision}(C.tree(),C.inputs({args})))

def Safety.total({binders}):
  L.defined({binders})
"""
    if entry:
        # A concrete inhabitant is required even if the body is total
        # on all inputs. Try empty lists, zero words and false flags.
        witness = "{==}"
        for t in reversed(capture.parameters):
            ty = capture.param_type(t)
            default = "False{}" if ty == "Bool" else "0n" if ty == "Nat" else "Nil{}"
            witness = f"({default}, {witness})"
        text += f"\ndef Safety.satisfiable():\n  {witness}\n"
    if expected is not None:
        text += f"""
def L.returns({binders}):
{return_proof(capture, names, expected)}
"""
    return text
