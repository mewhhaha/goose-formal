"""Check the first three initializer loops with the target's loop schedule."""
from pathlib import Path
import shutil
import subprocess
import sys

import diagnostic_sweep
import diagnostic_rows
from prefix_frames import HERE, ROOT
from trusted import bend, kernel, reference


def schedule(declarations):
    # Use the trip list in the real execution goal, including the limits
    # for the seed, nested character loops and rotation after the fills.
    _, sep, laws = declarations.partition("law execution:")
    assert sep
    [goal] = [line.strip() for line in laws.partition("law compiled:")[0].splitlines() if line.startswith("  {W.looped(")]
    prefix = "{W.looped(code(), inputs(p0, p1, p2, ptr0, ptr1), m, 32n, "
    suffix = ", W.NoCallee{}) == G.eval(C.tree(), C.inputs(p0, p1, p2), S.Modulo{m}) : S.Value}"
    assert goal.startswith(prefix) and goal.endswith(suffix)
    actual = goal[len(prefix):-len(suffix)]
    return f"""
def scheduled(+p0:List<&2,Nat>,+p1:List<&2,Nat>) ->
  {{trips(Nat.add(65n,1n),1n+S.count(p0),1n+S.count(p1)) == {actual} : W.Trips}}:
  {{==}}
"""


def reject_shorter(work, book):
    # Each fill needs a trip for the last, unsuccessful header check.
    # Hard-code just the third count to 65, leaving the other two
    # unchanged. The original decomposition must then fail in BendTT.
    terms = diagnostic_sweep.closure(book, "split")
    before = "(.Wasm_3a_Trip, (x0, ((.Wasm_3a_NoTrips, ()), ((finish x1 x2), ())))"
    after = before.replace("(x0,", f"({kernel.contract_nat(65)},")
    diagnostic_sweep.reject(work / "TripCount.bendtt", "split",
                            *diagnostic_sweep.substitute(terms, "trips", before, after))
    print("BendTT rejected a shortened trip count for the third fill")


def prove(work, data, companion, target):
    _, meta, declarations, _, _ = companion
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, work / path.name)
    proofs = HERE / "diagnostic_row_proofs"
    for name in ("DiagnosticCode", "DiagnosticFill", "DiagnosticIndex", "DiagnosticRepeat",
                 "DiagnosticRows", "DiagnosticWord", "TripFill", "TripFlow", "TripRepeat"):
        shutil.copyfile(proofs / f"{name}.bend", work / f"{name}.bend")
    diagnostic_rows.allocation(work)
    (work / "Target.bend").write_text(target)
    root = (proofs / "TripInitial.bend").read_text() + schedule(declarations)
    (work / "TripInitial.bend").write_text(root)
    subprocess.run([sys.executable, Path(bend.__file__), "bend", "TripInitial.bend", "-o", "Proof.bendtt"],
                   cwd=work, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    kernel.audit_encoding(book, data, meta)
    kernel.audit_links(book, data, meta)
    kernel.audit_scratch(book, meta["scratch_bytes"])
    print("Initializer reference audit", reference.audit(work, book, target=True, contracts=False))
    terms = reference.declarations(book)
    for name in ("scheduled", "split", "initialized"):
        assert name in terms, name
    del terms
    execution = diagnostic_sweep.closure(book, "initialized")
    for name in ("shape", "complete", "TripRepeat_3a_repeat", "TripRepeat_3a_finished"):
        assert name in execution, name
    # Bend specializes turn by loop handler. Only one instance belongs
    # to the initializer proof, even when the book contains several.
    turns = [n for n in execution if n.startswith("TripFill_3a_turn.")]
    assert len(turns) == 1, turns
    del execution
    print("Checked all three scheduled fills, snapshots and continuation")
    reject_shorter(work, book)
