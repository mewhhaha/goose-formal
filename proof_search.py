"""Generate candidate proofs. Every result must pass the ordinary kernel checks."""


def defined_law(safety):
    # Reuse the exact quantified totality goal, including its precondition.
    goal = safety.split("\nlaw satisfiable:")[0].split("\nlaw calls:")[0]
    return goal.replace("law total:", "law defined:")


def script(capture, contracts):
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
    return text
