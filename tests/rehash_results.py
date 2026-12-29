"""Recheck the journal and bucket trace when the executable stays unchanged."""
from pathlib import Path
import tempfile

from changes import reached
from trusted import kernel, reference


def full(receipt):
    checks = receipt["checks"]
    assert "partial" not in receipt
    assert {"total", "satisfiable", "execution", "compiled", "certified"} <= checks.keys()
    assert "rebuild" in receipt["claims"] and "LoopAgreement.bend" in receipt["artifacts_sha256"]
    # The guard guarantees an answer. Preserve the earlier machine guarantee
    # for every successful source evaluation, even outside the guard.
    assert "Requires_3a_entry" in checks["certified"]
    assert "Requires_3a_entry" not in checks["compiled"] and "Model_3a_run" in checks["compiled"]


def reject_result(folder, name, law, edits):
    proof = reference.declarations((folder / "Proof.bendtt").read_text())
    needed = reached(proof, [name])
    original = proof[law]
    intact = "\n\n".join(body for decl, body in proof.items() if decl in needed) + "\n"
    assert intact.count(original) == 1
    with tempfile.TemporaryDirectory() as work:
        case = Path(work)
        path = case / "Proof.bendtt"
        path.write_text(intact)
        kernel.kernel_check(case)
        for label, old, new in edits:
            assert original.count(old) == 1, label
            path.write_text(intact.replace(original, original.replace(old, new)))
            try:
                kernel.kernel_check(case)
            except ValueError as exc:
                assert f"In {name}:\nexpected: " in str(exc) and "\nobserved: " in str(exc), exc
            else:
                raise AssertionError(f"accepted the wrong {label}")
    print("Rejected", len(edits), "changes to", law)
