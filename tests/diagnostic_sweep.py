"""Recheck the seed and rotation steps after changing their actual model."""
import os
import subprocess
from pathlib import Path
import sys

from trusted import bend, kernel, reference


def closure(book, target):
    terms = reference.declarations(book)
    # Restrict the tests to the complete transitive support of the proof.
    seen = {target}
    pending = [target]
    for name in pending:
        for dep in reference.TOKEN.findall(terms[name]):
            if dep in terms and dep not in seen:
                pending.append(dep)
                seen.add(dep)
    return {name: text for name, text in terms.items() if name in seen}


def substitute(terms, model, before, after):
    original = "\n\n".join(terms.values()) + "\n"
    assert terms[model].count(before) == original.count(terms[model]) == 1
    changed = terms[model].replace(before, after)
    return original, original.replace(terms[model], changed)


def variants(book, target, model, *, shift=0):
    terms = closure(book, target)

    def operator(label):
        [name] = [k for k in terms if k.startswith("Semantics_3a_apply.") and f"Semantics_3a_{label} " in terms[k]]
        return name

    # The modular model has one extra initial argument for the modulus.
    # Then come the remaining fuel and v0, v1, ... in model order.
    if model.endswith("__3"):
        # In the prev2 store, use the exclusive endpoint as the index.
        revise, pair = operator("revise"), operator("pair")
        before, after = (f"({revise} x{7 + shift} ({pair} x{i + shift} (" for i in [10, 11])
    else:
        # In prev[j] = curr[j], read prev[j] a second time.
        column = operator("column")
        before, after = (f"({column} x{i + shift} (" for i in [9, 8])
        assert terms[model].count(after) == 1
    return substitute(terms, model, before, after)


def reject(path, name, original, changed):
    env = dict(os.environ, LEAN_STACK_SIZE_KB="4194304")
    assert original != changed
    for text in (original, changed):
        path.write_text(text)
        test = subprocess.run([kernel.kernel_path(), path], capture_output=True, text=True, env=env)
        if text == original:
            assert test.returncode == 0 and test.stdout.strip() == "ALL PROOFS CHECK", test
        else:
            assert test.returncode == 1, test
            assert test.stdout.startswith(f"SOME PROOFS FAIL\nIn {name}:\nexpected: "), test.stdout[:500]
            assert "\nobserved: " in test.stdout, test.stdout[:500]


def reject_steps(work, book, *, bindings=False):
    path = work / "CheckStep.bendtt"
    for module, label in [("DistanceSeed", "3"), ("DistanceRotate", "2")]:
        name = f"BINDINGS_3a_{module.lower()}__step" if bindings else module + "_3a_step"
        reject(path, name, *variants(book, name, "Model_3a_loop0__" + label))
    print("BendTT rejected a seed indexed by the endpoint and a rotation reading prev twice")


def audit(work, book):
    terms = reference.declarations(book)
    for module, names in [
        ("", "seed_result seed_at rotate_result rotate_at"),
        ("DistanceSeed_3a_", "step complete fuel"),
        ("DistanceRotate_3a_", "step complete"),
        ("DistanceCells_3a_", "initial read replace"),
        ("DistanceIndex_3a_", "prior earlier"),
        ("Model_3a_", "loop0_2 loop0_3"),
    ]:
        for name in names.split():
            assert module + name.replace("_", "__") in terms, (module, name)
    print("Source reference audit for the seed and rotation", reference.audit(work, book, False, False))


def prove(work):
    # Reuse the same regenerated Model.bend and checked library. Keep
    # this proof separate so the mutations need no Wasm support.
    folder = work / "Sweep"
    folder.mkdir()
    subprocess.run([sys.executable, Path(bend.__file__), "bend", "DistanceSweep.bend", "-o", "Sweep/Proof.bendtt"],
                   cwd=work, check=True)
    kernel.kernel_check(folder)
    book = (folder / "Proof.bendtt").read_text()
    audit(work, book)
    reject_steps(folder, book)
    print("Checked the seed and rotation at every column, including the untouched suffix")
