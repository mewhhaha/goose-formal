"""Synchronize both optimized row sweeps with the modular query model."""
import shutil
import subprocess
import sys
from pathlib import Path

import diagnostic_query
import diagnostic_modular
import diagnostic_sweep
from prefix_frames import HERE
from trusted import bend, kernel, reference


IMPORTS = """import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripLoop.bend as T
import ./TripSweep.bend as K
import ./TripRestore.bend as R
import ./TripModelClock.bend as H
import ./TripRelation.bend as B
"""

GOAL = """
def sweeps(+s:T.Stage,+env:List<&2,S.Value>,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  B.Together(m,s,env,n,p,xs,R.saved(s,ls),g,H.run(m,s,66n,env,g,0n,n),
    F.path(A.run(K.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m))):
  B.complete(s,env,n,p,xs,ls,g,m)
"""


def attach(work, inline, target):
    lower, _, _, _, fragments = inline
    # The row library includes standalone source expressions as well
    # as the shared table projection. Their helper has a different
    # input binding from the one inside the complete query.
    assert fragments.count("import ./Capture.bend as C") == 1
    (work / "LowerSource.bend").write_text(lower)
    (work / "Fragments.bend").write_text(fragments.replace("import ./Capture.bend as C", "import ./LowerSource.bend as C"))
    (work / "Target.bend").write_text(target)
    proofs = HERE / "diagnostic_row_proofs"
    for name in ("DiagnosticCode", "DiagnosticGrid", "DiagnosticIndex", "DiagnosticSource", "DiagnosticWord",
                 "TripAccess", "TripClock", "TripCopy", "TripCurrent", "TripFlow", "TripGrid", "TripLoop",
                 "TripModelClock", "TripNumbers", "TripRelation", "TripRestore", "TripSeed", "TripSweep"):
        shutil.copyfile(proofs / f"{name}.bend", work / f"{name}.bend")
    root = work / "Verify.bend"
    modular = root.read_text()
    assert modular.count("import Base\n") == 1
    root.write_text(modular.replace("import Base\n", "import Base\n" + IMPORTS) + GOAL)


def reject_changes(work, book):
    equation = "TripModelClock_3a_equation"
    for label, number in [("Seed", 3), ("Rotate", 2)]:
        model = f"Modular_3a_loop0__{number}"
        original, changed = diagnostic_sweep.variants(book, equation, model, shift=1)
        diagnostic_sweep.reject(work / (label + ".bendtt"), equation, original, changed)
    print("BendTT rejected a seed store at the endpoint and a rotation reading the previous row twice")

    target = "TripRestore_3a_same"
    terms = diagnostic_sweep.closure(book, target)
    # The last two saved slots carry distinct slice pointers.
    # Saving pointer 26 twice loses pointer 27 at the first backedge.
    before, after = (f"(Wasm_3a_get x0 +{kernel.contract_nat(k)})" for k in (27, 26))
    diagnostic_sweep.reject(work / "Pointer.bendtt", target,
                            *diagnostic_sweep.substitute(terms, "TripRestore_3a_other", before, after))
    print("BendTT rejected losing the second input pointer across rotation")


def audit(work, data, companion, book):
    cap, meta, _, _, _ = companion
    diagnostic_modular.audit(work, book, cap)
    kernel.audit_encoding(book, data, meta)
    kernel.audit_links(book, data, meta)
    kernel.audit_scratch(book, meta["scratch_bytes"])
    print("Sweep reference audit", reference.audit(work, book, target=True, contracts=False))
    terms = diagnostic_sweep.closure(book, "sweeps")
    for module, names in [
        ("TripRelation", "complete pair aligned"),
        ("TripCurrent", "complete step"),
        ("TripRestore", "complete aligned retained same"),
        ("TripModelClock", "complete repeat equation advance trapped"),
        ("TripClock", "complete run allowed failure"),
        ("TripSweep", "split advance jump"),
        ("TripLoop", "header next refresh"),
        ("TripCopy", "complete"),
        ("TripSeed", "complete"),
        ("Modular", "loop0_2 loop0_3"),
    ]:
        for name in names.split():
            assert module + "_3a_" + name.replace("_", "__") in terms, (module, name)
    print("Checked the scheduled seed and rotation loops against their modular source equations")


def prove(work, data, companion, inline, target):
    diagnostic_query.prepare(work, companion)
    diagnostic_modular.generate(work)
    attach(work, inline, target)
    subprocess.run([sys.executable, Path(bend.__file__), "bend", "Verify.bend", "-o", "Proof.bendtt"],
                   cwd=work, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    audit(work, data, companion, book)
    reject_changes(work, book)
