"""Generate unconditional success and cross-semantics agreement goals.

The proof search here is optional. The required kernel statements are
reconstructed independently in kernel.py.
"""

from itertools import product
import re


def automatic(capture, names):
    # First try conversion on symbolic inputs, splitting small boolean
    # signatures. Users can supply Safety.total for dependent arguments.
    lemma = "bit_result" if capture.predicate else "value_result"

    def witness(values):
        return f"R.{lemma}(Model.run({', '.join(values)}), Unit{{}})"

    booleans = [name for name, ty in zip(names, capture.parameters) if ty == 1]
    if not 0 < len(booleans) <= 6:
        return "  " + witness(names)
    lines = ["  match " + " ".join(booleans) + ":"]
    for pattern in product(("True{}", "False{}"), repeat=len(booleans)):
        replacements = dict(zip(booleans, pattern))
        lines.append(f"    case {' '.join(pattern)}:")
        lines.append("      " + witness([replacements.get(n, n) for n in names]))
    return "\n".join(lines)


def require_total(modules, capture, target, proof):
    names = [f"p{i}" for i in range(len(capture.parameters))]
    context = "".join(f"  for +{n}: {capture.param_type(t)}\n"
                      for n, t in zip(names, capture.parameters))
    args = ", ".join(names)
    result = "Maybe<&2, Bool>" if capture.predicate else "S.Value"
    payload = "Bool" if capture.predicate else "S.Atom"
    success = "Some{answer}" if capture.predicate else "S.Good{answer}"
    equality = f"{{Model.run({args}) == {success} : {result}}}"
    modules["Safety.bend"] = f"""import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law total:
{context}  (&answer:{payload} -> {equality})
"""
    imports = "import ./Safety.bend as Safety\n"
    if target:
        imports += "import ./Wasm.bend as W\n"
        for i, t in enumerate(capture.parameters):
            if t == 12:
                names.append(f"ptr{i}")
                context += f"  for +ptr{i}: Nat\n"
        if capture.reference:
            names.append("record")
            context += "  for +record: Nat\n"
        machine = f"W.run(Target.code(), Target.inputs({', '.join(names)}), m)"
        transport = "Target.compiled"
    else:
        machine = f"G.eval(C.tree(), C.inputs({args}), S.Modulo{{m}})"
        transport = "preservation"
    if capture.predicate:
        machine = f"S.predicate({machine})"
    check = imports + modules["Verify.bend"]
    if not re.search(r"^def Safety\.total\s*\(", proof, re.M):
        check += f"""
def Safety.total({args}):
{automatic(capture, names[:len(capture.parameters)])}
"""
    params = ", ".join(names + ["m"])
    modules["Verify.bend"] = check + f"""
law certified:
{context}  for +m: Nat
  (&answer:{payload} ->
    {equality} &
    {{{machine} == {success} : {result}}})

def certified({params}):
  R.together({payload}, {result}, answer => {success}, Model.run({args}),
    {machine}, Safety.total({args}),
    answer => ok => {transport}({params}, answer, ok))
"""
