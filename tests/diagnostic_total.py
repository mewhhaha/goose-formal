"""Generate and verify the source proof for diag_edit_distance.

The manual proof directory accepts one BINDINGS module. Give each helper
its own namespace, then emit the dependency order of the proof modules
in that file. The result is ordinary untrusted Bend source. The verifier
regenerates the model and checks every definition in BendTT.
"""
import gc
import json
from pathlib import Path
import re
import subprocess
import sys

import diagnostic_query
import diagnostic_sweep
import diagnostic_translation
from prefix_frames import ROOT
from trusted import kernel

IMPORT = re.compile(r'^import \./(\w+)\.bend as (\w+)\n', re.M)
LOCAL = re.compile(r'^def (\w+)\(', re.M)
NAME = re.compile(r'(?<![.\w])(?:(\w+)\.(\w+)|(\w+)(?=\())')


def flatten(work, roots):
    imports = {}
    scripts = {}
    seen = set()

    def add(module):
        if module in scripts:
            return
        assert module not in seen
        seen.add(module)
        source = (work / f"{module}.bend").read_text()
        aliases = {}
        for dep, alias in IMPORT.findall(source):
            if dep == 'Entry' or dep.startswith(('Source', 'Distance')):
                add(dep)
                aliases[alias] = dep.lower() + '_'
            else:
                imports[dep] = dep
                aliases[alias] = dep + '.'
        labels = set(LOCAL.findall(source))
        assert module in ('DistanceSave', 'DistanceTrace') or not re.search(r'^(?:law|type) ', source, re.M)

        def name(match):
            alias, label, own = match.groups()
            if alias is not None:
                return aliases.get(alias, alias + '.') + label
            return module.lower() + '_' + own if own in labels else own

        source = IMPORT.sub("", source).replace("import Base\n", "").strip()
        scripts[module] = NAME.sub(name, source)

    for root in roots:
        add(root)
    return ('import Base\n' + ''.join(f'import ./{dep}.bend as {alias}\n' for dep, alias in sorted(imports.items()))
            + '\n' + '\n\n'.join(scripts.values()) + '\n')


LAWS = """import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as E
import ./Goose.bend as G
import ./BINDINGS.bend as B

law answer:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +limit: Nat
  for allowed: {G.eval(E.entry(),C.inputs(xs,ys,limit),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ys,limit) == S.word(B.distancespec_answer(xs,ys,limit)) : S.Value}
"""


PROOF = """import Base
import ./Semantics.bend as Semantics
import ./Model.bend as Model
import ./Capture.bend as Capture
import ./Goose.bend as Goose
import ./BINDINGS.bend as Bindings
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def translation(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat) ->
  {Model.run(xs,ys,limit) == Goose.eval(Capture.tree(),Capture.inputs(xs,ys,limit),Semantics.Exact{}) : Semantics.Value}:
  Bindings.sourcequery_translation(xs,ys,limit)

def Laws.answer(xs,ys,limit,allowed):
  Bindings.distanceexact_total(xs,ys,limit,allowed)

def Safety.total(xs,ys,limit,allowed):
  (Semantics.Word{Bindings.distancespec_answer(xs,ys,limit)},Laws.answer(xs,ys,limit,allowed))

def Safety.satisfiable():
  ([],([], (0n,Bindings.entry_witness())))
"""


def assemble(work, proofs):
    diagnostic_translation.generate(work)
    bindings = flatten(work, ["SourceQuery", "DistanceExact"])
    (proofs / "BINDINGS.bend").write_text(bindings)
    (proofs / "PROOF.bend").write_text(PROOF)
    (proofs / "LAWS.bend").write_text(LAWS)


def reject_changes(work, book):
    def symbol(module, name):
        return "BINDINGS_3a_" + module.lower() + "__" + name

    def reject(key, target, fn, before, after):
        terms = diagnostic_sweep.closure(book, target)
        diagnostic_sweep.reject(work / (key + ".bendtt"), target, *diagnostic_sweep.substitute(terms, fn, before, after))
        print("Rejected", key)

    # Extend the ASCII uppercase range by one byte past Z.
    reject("Lower", symbol("DistanceLetter", "lower"), "Model_3a_fn89451",
           f"(Semantics_3a_word {kernel.contract_nat(90)})", f"(Semantics_3a_word {kernel.contract_nat(91)})")
    # Cut off on a tie, changing the result at an equal row minimum.
    reject("Guard", symbol("DistanceGuard", "exact"), symbol("DistanceGuard", "reject"),
           "Cmp.is__gt", "Cmp.is__ge")
    # Rescan the row using len(a) as the last column instead of len(b).
    before = f"({symbol('DistanceMinimum', 'least')} (Semantics_3a_count x2) +x9)"
    reject("WrongWidth", symbol("DistanceResult", "formula"), symbol("DistanceSpec", "walk"),
           before, before.replace("count x2", "count x1"))
    # Feed the previous row to the second sweep in place of curr.
    before = f"({symbol('DistanceSweep', 'second')} x8 +(.Zero, ()) x5 +x6)"
    reject("OldRow", symbol("DistanceResult", "formula"), symbol("DistanceSpec", "continued"),
           before, before.replace("+x6", "+x5"))


def verify(checkout, proofs, *, optimized=False):
    host = checkout / "selfhost"
    command = [sys.executable, ROOT / "gooxedo"]
    conditions = diagnostic_query.CONDITIONS
    target = ["--wasm", "-O2"] if optimized else []
    proof = subprocess.run([*command, "verify", host / "main.goose", diagnostic_query.NAME, proofs,
                            "--module", host / "checker.goose", "--general", "--library", "--contracts", conditions,
                            *target],
                           stdout=subprocess.PIPE, text=True)
    print(proof.stdout, end="")
    proof.check_returncode()
    receipt = Path(proof.stdout.splitlines()[-1])
    subprocess.run([*command, "replay", receipt, "--kernel-only"], check=True)
    data = json.loads(receipt.read_text())
    assert data["verdict"] == "ALL PROOFS CHECK" and data["function"] == diagnostic_query.NAME
    assert "partial" not in data and "assumes" not in data and "contracts" in data
    assert {"translation", "preservation", "total"} <= data["checks"].keys()
    if optimized:
        assert {"execution", "compiled", "certified"} <= data["checks"].keys()
    assert "answer" in data["claims"]
    return receipt.parent


def prove(work, companion, checkout, proofs):
    diagnostic_query.prepare(work, companion)
    proofs.mkdir(parents=True, exist_ok=True)
    assemble(work, proofs)
    gc.collect()
    folder = verify(checkout, proofs)
    # The fresh source compilation and the archived optimized module
    # must agree on the model and captured query used for this proof.
    for name in ("Model.bend", "Capture.bend"):
        assert (work / name).read_bytes() == (folder / name).read_bytes(), name
    reject_changes(work, (folder / "Proof.bendtt").read_text())
