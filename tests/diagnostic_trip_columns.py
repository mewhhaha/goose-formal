"""Check the real inner machine loop against its regenerated modular model."""
from pathlib import Path
import shutil
import subprocess
import sys

import diagnostic_modular
import diagnostic_query
import diagnostic_rows
import diagnostic_sweep
from prefix_frames import HERE
from trusted import bend, kernel, reference


MODULES = """
Access After Attempt Bank Best Candidate Cell CellSource Charge Choose Copy Cross Fee Flow Gate Grid
InnerHead InnerMachine InnerModel InnerRelation InnerSource InnerState Join Load Lower Minimum Numbers
Offer Older Options Pending Predecessors Price Read Retain Save Swap Three Up
""".split()

GOAL = """import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./TripBank.bend as B
import ./TripInnerRelation.bend as R
import ./TripPending.bend as P

def columns(+k:Nat,+m:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
            +limit:Nat,+i:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,
            ok:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n,i,ca,prior)) : W.Locals}) ->
  R.Together(p,xs,q,ys,limit,i,ca,prior,g,
    P.run(m,k,env,ys,i,ca,prior,g,S.word(1n),i),R.machine(k,ls,g,m)):
  R.complete(k,m,env,p,xs,q,ys,limit,i,ca,prior,ls,g,ok)
"""


def attach(data, work, inline, target):
    # This book uses the unmodified standalone capture of diag_lower_byte
    # for its generated execution theorem. --modular checks the complete
    # diagnostic capture against the same freshly generated Modular.bend.
    (work / "Target.bend").write_text(target)
    diagnostic_rows.library(data, work, inline)
    proofs = HERE / "diagnostic_row_proofs"
    for module in MODULES:
        name = f"Trip{module}.bend"
        shutil.copyfile(proofs / name, work / name)
    (work / "Verify.bend").write_text(GOAL)


def qualified(module, name):
    return module + "_3a_" + name.replace("_", "__")


def reject_changes(work, book, symbol=qualified):
    target = symbol("TripInnerModel", "opened")
    terms = diagnostic_sweep.closure(book, target)

    def operator(label):
        [found] = [name for name in terms if name.startswith("Semantics_3a_apply.")
                   and "Semantics_3a_" + label + " " in terms[name]]
        return found

    # v7 is prev and v8 is curr. The modular policy and the remaining
    # fuel precede all bound arguments. Change only the prev[j]+1 read.
    before, after = (f"({operator('column')} x{i} ({operator('pair')} x16 (" for i in [9, 10])
    diagnostic_sweep.reject(work / "Previous.bendtt", target,
                            *diagnostic_sweep.substitute(terms, symbol("Modular", "loop0_1"), before, after))
    print("BendTT rejected an inner model reading curr[j] in place of prev[j]")

    target = symbol("TripPending", "store")
    terms = diagnostic_sweep.closure(book, target)
    before, after = (f"(Nat.mul x6 +{kernel.contract_nat(k)})" for k in (8, 4))
    diagnostic_sweep.reject(work / "Stride.bendtt", target,
                            *diagnostic_sweep.substitute(terms, symbol("TripPending", "updated"), before, after))
    print("BendTT rejected a four-byte stride in the curr history")


def audit(work, data, companion, inline, book):
    _, meta, _, _, _ = companion
    lower, functions, helper, _, _ = inline
    kernel.audit_tree(book, lower, functions)
    kernel.audit_encoding(book, data, helper, 594)
    kernel.audit_encoding(book, data, meta)
    kernel.audit_links(book, data, meta)
    kernel.audit_scratch(book, meta["scratch_bytes"])
    print("Column reference audit", reference.audit(work, book, target=True, contracts=False))
    terms = diagnostic_sweep.closure(book, "columns")
    for module, names in [
        ("TripInnerRelation", "complete compiled split"),
        ("TripInnerMachine", "repeat guarded permitted trapped jump"),
        ("TripInnerSource", "repeat guarded permitted advance"),
        ("TripInnerState", "clock stable decode"),
        ("TripInnerModel", "opened prefix older"),
        ("TripPending", "complete store increment"),
        ("TripCellSource", "complete missing outside"),
        ("TripCell", "complete"),
        ("TripSwap", "complete"),
        ("TripSave", "complete"),
        ("TripLower", "complete inline"),
        ("DiagnosticLower", "lower standalone"),
        ("Helper", "execution"),
        ("Modular", "loop0_1 fn89451"),
    ]:
        for name in names.split():
            term = qualified(module, name)
            assert term in terms, term
    print("Checked the scheduled column loop against its modular model, including bounds, transposition and minimum")


def prove(work, data, companion, inline, target):
    diagnostic_query.prepare(work, companion)
    diagnostic_modular.model(work)
    attach(data, work, inline, target)
    subprocess.run([sys.executable, Path(bend.__file__), "bend", "Verify.bend", "-o", "Proof.bendtt"],
                   cwd=work, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    audit(work, data, companion, inline, book)
    reject_changes(work, book)
