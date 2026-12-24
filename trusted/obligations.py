"""Generate unconditional success and cross-semantics agreement goals.

The proof search here is optional. The required kernel statements are
reconstructed independently in kernel.py.
"""

from itertools import product
import re


def offset_cases(capture, step):
    # Expose the finite prefix inspected by this read. The final
    # branch quantifies over the entire remaining list, and the
    # induction handles all offsets.
    width = max((1 << (n["type_id"] - 6) for n in capture.evidence["nodes"]
                 if n["kind"] == 19 and n["integer"] == 50 and n["type_id"] in (7, 8, 9)),
                default=1)
    body = "  match p0 p1:\n    case Nil{} 1n+i:\n      {==}\n"
    heads = ""
    for i in range(width + 1):
        body += f"    case {heads}Nil{{}} 0n:\n      {{==}}\n"
        heads += f"x{i} <> "
    body += f"    case {heads}t 0n:\n      {{==}}\n"
    body += "    case h <> t 1n+i:\n      " + step
    return body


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


def conditional_run(writer, contracts, placed=None):
    """Whether the compiled run is only claimed under the entry condition.

    A writer beside records prints a number of a table through a call. The
    source prints the stored number and the machine its 64 bits, which are
    the same only if the condition says that the number fits.

    The machine for index arrays counts its loops by the lengths of the
    arrays, which is enough for the inputs that the condition admits.
    """
    return bool((placed or writer and writer.get("deferred") and "position" in writer)
                and contracts and contracts.entry)


def require_total(modules, capture, target, proof, contracts=None, manual_calls=False, partial=False):
    """State when the source has an answer, and that the compiled code then has the same one.

    With `partial` only the second part is stated. LAWS.bend then says that
    the model and the captured tree agree for every input.
    """
    names = [f"p{i}" for i in range(len(capture.parameters))]
    context = "".join(f"  for +{n}: {capture.param_type(i)}\n"
                      for i, n in enumerate(names))
    args = ", ".join(names)
    result = "Maybe<&2, Bool>" if capture.predicate else "S.Value"
    payload = "Bool" if capture.predicate else "S.Atom"
    success = "Some{answer}" if capture.predicate else "S.Good{answer}"
    equality = f"{{Model.run({args}) == {success} : {result}}}"
    entry = contracts and contracts.entry
    calls = contracts and contracts.calls
    condition = (f"{{G.eval(Requires.entry(), C.inputs({args}), S.Exact{{}}) == "
                 "S.bit(True{}) : S.Value}")
    premise = f"  for allowed: {condition}\n" if entry else ""
    extra = ["allowed"] if entry else []
    total_args = ", ".join(names + extra)
    dependencies = ""
    if contracts:
        dependencies = ("import ./Goose.bend as G\nimport ./Capture.bend as C\n"
                        "import ./Contracts.bend as K\nimport ./Requires.bend as Requires\n")
    modules["Safety.bend"] = f"""import Base
import ./Semantics.bend as S
import ./Model.bend as Model
{dependencies}
law total:
{context}{premise}  (&answer:{payload} -> {equality})
"""
    if entry:
        witness = condition
        for i, n in reversed(list(enumerate(names))):
            witness = f"(&{n}:{capture.param_type(i)} -> {witness})"
        modules["Safety.bend"] += f"\nlaw satisfiable:\n  {witness}\n"
    if contracts and contracts.effect:
        modules["Safety.bend"] += f"""
law effect:
{context}{premise}  {{G.eval(C.tree(), C.inputs({args}), S.Exact{{}}) ==
    G.eval(Requires.effect(), C.inputs({args}), S.Exact{{}}) : S.Value}}
"""
    agreements = [("calls", "rules")] if calls else []
    if contracts and contracts.summaries:
        agreements.append(("summaries", "summaries"))
    for law, rules in agreements:
        modules["Safety.bend"] += f"""
law {law}:
{context}{premise}  {{G.eval(K.enforce(C.tree(), Requires.{rules}()), C.inputs({args}), S.Exact{{}}) ==
    G.eval(C.tree(), C.inputs({args}), S.Exact{{}}) : S.Value}}
"""
    if partial:
        modules["Safety.bend"] = "import Base\n"
        whole = f"G.eval(C.tree(), C.inputs({args}), S.Exact{{}})"
        if capture.predicate:
            whole = f"S.predicate({whole})"
        modules["LAWS.bend"] = f"""import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C

law defined:
{context.replace("for +", "for ")}  {{Model.run({args}) == {whole} : {result}}}
"""
    imports = "import ./Safety.bend as Safety\n"
    if contracts:
        imports += "import ./Requires.bend as Requires\n"
    if manual_calls:
        imports += "import ./CALLS.bend as Calls\n"
    if target:
        imports += "import ./Wasm.bend as W\n"
        for i, t in enumerate(capture.parameters):
            # A text field has its address beside its record's other tables.
            if t == 12 and i >= len(capture.fields) or capture.slice_input(i, t):
                names.append(f"ptr{i}")
                context += f"  for +ptr{i}: Nat\n"
        for pointer in capture.record_pointers + capture.table_pointers:
            names.append(pointer)
            context += f"  for +{pointer}: Nat\n"
        for i, _ in enumerate(target[0].metadata.get("static_views", [])):
            names.append(f"image{i}")
            context += f"  for +image{i}: Nat\n"
        if target[0].metadata.get("result_abi") == "indirect":
            names.append("dest")
            context += "  for +dest: Nat\n"
        machine = capture.machine("Target.", ", ".join(names), target[0].metadata)
        transport = "Target.compiled"
        guard = ", allowed" if conditional_run(capture.writer, contracts, capture.placed) else ""
    else:
        machine = f"G.eval(C.tree(), C.inputs({args}), S.Modulo{{m}})"
        transport, guard = "preservation", ""
    if capture.predicate:
        machine = f"S.predicate({machine})"
    check = imports + modules["Verify.bend"]
    if calls and not manual_calls and not re.search(r"^def Safety\.calls\s*\(", proof, re.M):
        body = "  {==}"
        if capture.parameters == [12, 5] and capture.memory and not (capture.reference or capture.writer):
            step = "Safety.calls(t, i, allowed)" if entry else "Safety.calls(t, i)"
            body = offset_cases(capture, step)
        check += f"\ndef Safety.calls({total_args}):\n{body}\n"
    if not partial and not re.search(r"^def Safety\.total\s*\(", proof, re.M):
        check += f"""
def Safety.total({total_args}):
{automatic(capture, names[:len(capture.parameters)])}
"""
    params = ", ".join(names + ["m"])
    if partial:
        modules["Verify.bend"] = check + f"""
law certified:
{context}  for +m: Nat
  for answer: {payload}
  for ok: {equality}
  {{{machine} == {success} : {result}}}

def certified({params}, answer, ok):
  {transport}({params}, answer, ok)
"""
        return
    modules["Verify.bend"] = check + f"""
law certified:
{context}  for +m: Nat
{premise}  (&answer:{payload} ->
    {equality} &
    {{{machine} == {success} : {result}}})

def certified({", ".join(names + ["m"] + extra)}):
{"  +allowed = allowed" + chr(10) if guard else ""}  R.together({payload}, {result}, answer => {success}, Model.run({args}),
    {machine}, Safety.total({total_args}),
    answer => ok => {transport}({params}{guard}, answer, ok))
"""
