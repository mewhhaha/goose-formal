"""Run python3 tests/signed_decimal_text.py for the pure #197 sign layer.

Check both the parameterized sign laws and their pure decimal instantiation.
This checks no compiler or writer body.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from trusted import bend, kernel, reference


def check(folder):
    for src in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(src, folder / src.name)
    for name in ("DecimalCapacity.bend", "DecimalLoop.bend", "SignedDecimal.bend"):
        shutil.copyfile(HERE / name, folder / name)
    env = dict(os.environ)
    cmd = bend.command("bend", folder, env)
    subprocess.run([*cmd, "SignedDecimal.bend", "-o", "Proof.bendtt"], cwd=folder, env=env, check=True)
    kernel.kernel_check(folder)
    book = (folder / "Proof.bendtt").read_text()
    terms = reference.declarations(book)
    for case in ("zero", "minimum", "maximum"):
        statement = terms[case + "64"].splitlines()[0]
        assert f"({case.capitalize()} +{kernel.nat(63)} " in statement
    assert {"positive", "negative", "nonzero"} <= terms.keys()
    assert terms["unsigned"].splitlines()[0] == (
        f"unsigned : ∀+x0 : Nat -> ∀x1 : (Signed_3a_Below {kernel.nat(0)} x0) -> "
        f"∀x2 : (Signed_3a_Below x0 (Signed_3a_weight {kernel.nat(64)})) -> (Digits x0 +(emit x0)) ="
    )
    assert {"positive64", "negative64", "collect", "DecimalLoop_3a_rotate"} <= terms.keys()
    print("BendTT checked signed decimal sign, prefix and digits", kernel.digest(book.encode()))

    # Change just the implementation in each copy. Require a type mismatch
    # at the stated law, never a parsing failure or an exhausted kernel.
    probe = folder / "Probe.bendtt"
    for name, before, after, law in [
        ("render", "(.Con, (" + kernel.nat(48), "(.Con, (" + kernel.nat(49), "zero"),
        ("render", "(.Con, (" + kernel.nat(45), "(.Con, (" + kernel.nat(43), "negative"),
        ("render", "Semantics_3a_concat x2 (x5", "Semantics_3a_concat (.Nil, ()) (x5", "positive"),
        ("magnitude", "Nat.sub", "Nat.add", "negative"),
        ("magnitude", "Signed_3a_weight", "Signed_3a_mask", "negative"),
        ("gather", "Nat.div", "Nat.mod", "collect"),
        ("gather", "Nat.mod", "Nat.div", "collect"),
        ("gather", "Nat.add " + kernel.nat(48), "Nat.add " + kernel.nat(49), "collect"),
        ("emit", "gather " + kernel.nat(20), "gather " + kernel.nat(19), "unsigned"),
    ]:
        term = terms[name]
        assert term.count(before) == 1
        probe.write_text(book.replace(term, term.replace(before, after)))
        result = subprocess.run([kernel.kernel_path(), probe], capture_output=True, text=True)
        assert result.returncode == 1 and result.stdout.startswith(
            f"SOME PROOFS FAIL\nIn {law}:\nexpected: ") and "\nobserved: " in result.stdout, law
    print("Rejected changed zero, sign, prefix, subtraction and sign weight")
    print("Rejected changed quotient, remainder, digit byte and place count")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
