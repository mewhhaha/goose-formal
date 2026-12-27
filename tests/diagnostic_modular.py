"""Check the execution-side source model of diag_edit_distance.

The helper model is untrusted notation. BendTT has to establish the
equality to the captured Goose program for every modulus and every
input, without any precondition about the lengths or the increment.
"""
import json
import os
import re
import subprocess

import diagnostic_query
import diagnostic_sweep
import diagnostic_translation
from trusted import bend, kernel, reference


def parameterize(text, names):
    # Add the policy parameter to declarations and to calls, including
    # the recursive back edges. Other library functions keep their ABI.
    pattern = re.compile(r"(?<![.\w])(def )?(?:" + "|".join(map(re.escape, names)) + r")\(")
    text = pattern.sub(lambda m: m[0] + ("+m:Nat," if m[1] else "m,"), text)
    return text.replace("S.Exact{}", "S.Modulo{m}")


def model(work):
    text = (work / "Model.bend").read_text()
    functions = re.findall(r"^def (\w+)\(", text, re.M)
    assert set(functions) == {"run", "callee0", "fn89451", "fn89472", *(f"loop0_{i}" for i in range(4))}
    (work / "Modular.bend").write_text(parameterize(text, functions))
    return functions


def generate(work):
    diagnostic_translation.generate(work)
    functions = model(work)
    helpers = ["alias", "branch", "assign", "tick", "nested", "conclude"]
    reader = work / "DistanceReaders.bend"
    reader.write_text(parameterize(reader.read_text(), helpers))
    calls = ["invalid", "stopped", "agree", "start", "result", "translation"]
    calls.extend(f"{name}.start" for name in diagnostic_translation.LABEL.values())
    calls.extend(f"K.{name}" for name in helpers)
    calls.extend(f"M.{name}" for name in functions)
    for name in [*diagnostic_translation.LABEL.values(), "Query"]:
        path = work / f"Source{name}.bend"
        text = path.read_text().replace("./Model.bend as M", "./Modular.bend as M")
        path.write_text(parameterize(text, calls))

    (work / "Verify.bend").write_text("""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Modular.bend as M
import ./SourceQuery.bend as P

def linked(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+m:Nat) ->
  {M.run(m,xs,ys,limit) == G.eval(C.tree(),C.inputs(xs,ys,limit),S.Modulo{m}) : S.Value}:
  P.translation(m,xs,ys,limit)
""")


def check_mutations(work, book):
    target = "SourceCell_3a_agree"
    model = "Modular_3a_loop0__1"
    terms = diagnostic_sweep.closure(book, target)

    def operator(label):
        [name] = [k for k in terms if k.startswith("Semantics_3a_apply.") and f"Semantics_3a_{label} " in terms[k]]
        return name

    # x0 is the modulus. x1 is remaining fuel, x3 the second input,
    # x9 the preceding row and x16 the column. Change only prev[j]+1
    # to checked arithmetic, keeping all other operations modular.
    mode = "(.Semantics_3a_Modulo, (x0, ()))"
    before = ("(Semantics_3a_calculate (.Semantics_3a_Plus, ()) (.False, ()) " + mode
              + f" ({operator('column')} x9 ({operator('pair')} x16 (")
    after = before.replace(mode, "(.Semantics_3a_Exact, ())")
    diagnostic_sweep.reject(work / "Policy.bendtt", target,
                            *diagnostic_sweep.substitute(terms, model, before, after))

    # Change lower(b[j-2]) in the transposition test to lower(b[j-1]).
    # Leave the ordinary current-character read and both row keys alone.
    before, after = (f"(Modular_3a_fn89451 +x0 +({operator('index')} x3 "
                     f"(Semantics_3a_calculate (.Semantics_3a_Minus, ()) (.False, ()) {mode} "
                     f"x16 (Semantics_3a_word {kernel.contract_nat(k)}" for k in [2, 1])
    diagnostic_sweep.reject(work / "Older.bendtt", target,
                            *diagnostic_sweep.substitute(terms, model, before, after))
    print("BendTT rejected a checked increment and a transposition reading the current byte")


def audit(work, book, cap):
    modules = cap.modules()
    functions = json.loads(modules["capture.json"])
    signature = {name: getattr(cap, name)
                 for name in ("parameters", "results", "memory", "reference", "globals", "writer")}
    kernel.audit_tree(book, modules["Capture.bend"], functions["functions"])
    kernel.audit_inputs(book, signature, functions, "diag_edit_distance", None)
    terms = reference.declarations(book)
    statement = ("linked : ∀+x0 : (List -.Q2 -Nat) -> ∀+x1 : (List -.Q2 -Nat) -> ∀+x2 : Nat -> ∀+x3 : Nat -> "
                 "{(Modular_3a_run +x3 +x0 +x1 +x2) == (Goose_3a_eval Capture_3a_tree +(Capture_3a_inputs x0 x1 x2) "
                 "+(.Semantics_3a_Modulo, (x3, ()))) : Semantics_3a_Value} =")
    assert terms["linked"].splitlines()[0] == statement
    for name in diagnostic_translation.LABEL.values():
        for goal in ("agree", "start", "turn", "prepared"):
            assert f"Source{name}_3a_{goal}" in terms, (name, goal)
    print("Modular source reference audit", reference.audit(work, book, target=False, contracts=False))


def prove(work, companion):
    cap = companion[0]
    diagnostic_query.prepare(work, companion)
    generate(work)
    env = dict(os.environ)
    command = bend.command("bend", work, env)
    subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    audit(work, book, cap)
    print("Checked the complete modular source translation for all inputs and moduli")
    check_mutations(work, book)
