"""Recheck the exported proof bytes with BendTT and audit their statements."""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess


VERDICT = "ALL PROOFS CHECK"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def kernel_path():
    # Match the cache key in Bend 2.0.41's bend2/safe.ts. The first
    # --verdict invocation builds this kernel on a standard installation.
    if os.environ.get("BENDTT"):
        path = shutil.which(os.environ["BENDTT"])
        if not path:
            raise ValueError("BENDTT must name a runnable BendTT kernel")
        return Path(path).resolve()
    home = Path.home() / ".bend"
    directory = Path(os.environ.get("BEND_DIR", home / "bend2"))
    source = directory / "bendtt.lean"
    if source.is_file():
        key = digest(b"4.34.0\0" + source.read_bytes())[:16]
        kernel = home / "bendtt" / key / "bendtt"
        if kernel.is_file():
            return kernel
    raise ValueError("set BENDTT to your compiled BendTT kernel, or run bend --verdict first")


def kernel_check(folder):
    kernel = kernel_path()
    env = dict(os.environ, LEAN_STACK_SIZE_KB="4194304")
    result = subprocess.run([kernel, folder / "Proof.bendtt"], env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or result.stdout.strip() != VERDICT:
        raise ValueError(f"BendTT rejected the saved proof\n{result.stdout.strip()}")
    return {"sha256": digest(kernel.read_bytes())}


def nat(v):
    if type(v) is not int or not 0 <= v <= 255:
        raise ValueError("outside supported kernel byte or index range")
    return "(.Succ, (" * v + "(.Zero, ())" + ", ()))" * v


def vector(items):
    values = list(items)
    return ("".join("(.Con, (" + v + ", (" for v in values)
            + "(.Nil, ())" + ", ())))" * len(values))


def audit_encoding(kernel, module, target, callee=None):
    # Reconstruct the expected kernel statement from the actual byte span.
    # This never consults the decoded instructions or the Bend source.
    start, end = target["instruction_offset"], target["end_offset"]
    if not 0 <= start < end <= len(module):
        raise ValueError("invalid Wasm instruction span")
    data = module[start:end]
    suffix = str(callee) if callee is not None else ""
    label = "callee" + suffix if suffix else "code"
    statement = f"Target_3a_encoding{suffix} : {{(Encode_3a_bytes Target_3a_{label}) == "
    if statement + vector(map(nat, data)) + " : (List -.Q2 -Nat)} =" not in kernel.splitlines():
        raise ValueError("Wasm instructions differ from the BendTT encoding theorem")
    return digest(data)


def audit_links(kernel, module, target):
    callees = {}
    for entry in target["callees"]:
        i = entry["function_index"]
        if i in callees or i == target["function_index"]:
            raise ValueError("duplicate Wasm function binding")
        callees[i] = entry
    links = []
    used = set()
    for i, arity in target["calls"]:
        if i not in callees or len(callees[i]["parameters"]) != arity:
            raise ValueError("missing Wasm callee or wrong arity")
        links.append(f"(.Encode_3a_Link, ({nat(i)}, ({nat(arity)}, (Target_3a_callee{i}, ()))))")
        used.add(i)
    line = ("Target_3a_linkage : {(Encode_3a_calls Target_3a_code) == "
            + vector(links) + " : (List -.Q2 -Encode_3a_Binding)} =")
    if used != set(callees) or line not in kernel.splitlines():
        raise ValueError("Wasm call graph differs from the BendTT linkage theorem")
    return {str(i): audit_encoding(kernel, module, entry, i) for i, entry in callees.items()}


def exact_checks(kernel, signature, wasm):
    """Match the whole theorem, including quantifiers and all premises.

    Reconstruct the expected BendTT terms from the checked signature, without
    parsing either the generator's Bend source or the user's proof script.
    """
    params = signature["parameters"]
    memory = signature["memory"]
    if wasm is not None and wasm["memory"] != memory:
        raise ValueError("inconsistent memory profile")
    predicate = not signature.get("reference") and signature["results"] == [1]
    result = "(Maybe -.Q2 -Bool)" if predicate else "Semantics_3a_Value"
    payload = "Bool" if predicate else "Semantics_3a_Atom"
    constructor = ".Some" if predicate else ".Semantics_3a_Good"
    formals = ["Bool" if t == 1 else "(List -.Q2 -Nat)" if memory and t == 12 else "Nat"
               for t in params]
    count = len(params)

    def bind(types, reuse=False):
        mark = "+" if reuse else ""
        return "".join(f"∀{mark}x{i} : {ty} -> " for i, ty in enumerate(types))

    def apply(label, args):
        return f"({label} {' '.join(args)})" if args else label

    model = apply("Model_3a_run", [f"+x{i}" for i in range(count)])
    env = apply("Capture_3a_inputs", [f"x{i}" for i in range(count)])

    def evaluate(modulus=None):
        policy = ("(.Semantics_3a_Exact, ())" if modulus is None
                  else f"(.Semantics_3a_Modulo, (x{modulus}, ()))")
        return f"(Goose_3a_eval Capture_3a_tree +{env} +{policy})"

    def observe(term):
        return f"(Semantics_3a_predicate {term})" if predicate else term

    def answers(term, i):
        return f"{{{term} == ({constructor}, (x{i}, ())) : {result}}}"

    def transfer(inputs, runner, reuse):
        i = len(inputs)
        return (bind(inputs, reuse) + f"∀x{i} : {payload} -> ∀x{i+1} : {answers(model, i)} -> "
                + answers(observe(runner), i))

    expected = {
        "translation": bind(formals) + f"{{{model} == {observe(evaluate())} : {result}}}",
        "preservation": transfer(formals + ["Nat"], evaluate(count), False),
        "Safety_3a_total": (bind(formals, True) + f"(Exists -{payload} -λ-x{count} => "
                            + answers(model, count) + ")"),
    }
    inputs = formals + ["Nat"]
    runner = evaluate(count)
    if wasm is not None:
        actuals = [f"+x{i}" if memory and t == 12 else f"x{i}" for i, t in enumerate(params)]
        pointers = params.count(12) + int(bool(signature.get("reference")))
        actuals += [f"x{count+i}" for i in range(pointers)]
        inputs = formals + ["Nat"] * (pointers + 1)
        slots = apply("Target_3a_inputs", actuals)
        m = len(actuals)
        runner = f"(Wasm_3a_run Target_3a_code {slots} x{m})"
        expected["Target_3a_execution"] = (bind(inputs)
            + f"{{{runner} == {evaluate(m)} : Semantics_3a_Value}}")
        expected["Target_3a_compiled"] = transfer(inputs, runner, True)
    i = len(inputs)
    expected["certified"] = (bind(inputs, True) + f"(Exists -{payload} -λ-x{i} => "
                             + f"(Pair -{answers(model, i)} -{answers(observe(runner), i)}))")
    statements = set(kernel.splitlines())
    for name, body in expected.items():
        if f"{name} : {body} =" not in statements:
            raise ValueError(f"unexpected {name} statement in BendTT")
    return {name.split("_3a_")[-1]: body for name, body in expected.items()}


def audit(folder, target=None, signature=None):
    # Check linkage. A human must still review the laws for strength.
    laws = (folder / "LAWS.bend").read_text()
    kernel = (folder / "Proof.bendtt").read_text()
    names = re.findall(r"^law ([A-Za-z][A-Za-z0-9_]*):", laws, re.M)
    if not names or len(names) != len(re.findall(r"^law\b", laws, re.M)):
        raise ValueError("expected named 'law name:' declarations in LAWS.bend")
    if not re.search(r"^Model_3a_run : ", kernel, re.M):
        raise ValueError("generated Model.run missing from BendTT")
    claims = {}
    for name in names:
        encoded = "LAWS_3a_" + name.replace("_", "__")
        match = re.search(rf"^{encoded} : (.+) =$", kernel, re.M)
        if not match or not re.search(r"\bModel_3a_run\b", match[1]):
            raise ValueError(f"law {name} must refer directly to Model.run")
        claims[name] = match[1]
    checks = exact_checks(kernel, signature, target) if signature else {}
    if signature and signature.get("reference"):
        for name in ("advance_bound", "first_addend", "second_addend"):
            label = "Bounds_3a_" + name.replace("_", "__")
            statement = re.search(rf"^{label} : (.+) =$", kernel, re.M)
            if not statement:
                raise ValueError(f"missing {name} statement in BendTT")
            checks[name] = statement[1]
    # Format 3 receipts predate unconditional totality and exact statement checks.
    for name in (() if signature else ("translation", "preservation")):
        statement = re.search(rf"^{name} : (.+) =$", kernel, re.M)
        if not statement or not all(word in statement[1] for word in
                                    ("Model_3a_run", "Goose_3a_eval", "Capture_3a_tree")):
            raise ValueError(f"missing {name} statement in BendTT")
        checks[name] = statement[1]
    if target is not None:
        module = (folder / "Module.wasm").read_bytes()
        checks["encoded_instructions_sha256"] = audit_encoding(kernel, module, target)
        if "calls" in target or "Target_3a_linkage : " in kernel:
            checks["encoded_callees_sha256"] = audit_links(kernel, module, target)
        if target.get("memory"):
            for name in ("absolute_load", "load_in_bounds", "no_address_wrap", "effective_address"):
                label = "Memory_3a_" + name.replace("_", "__")
                statement = re.search(rf"^{label} : (.+) =$", kernel, re.M)
                if not statement:
                    raise ValueError(f"missing {name} statement in BendTT")
                checks[name] = statement[1]
        legacy = [("execution", "Goose_3a_eval"), ("compiled", "Model_3a_run")]
        for name, reference in ([] if signature else legacy):
            statement = re.search(rf"^Target_3a_{name} : (.+) =$", kernel, re.M)
            if not statement or not all(word in statement[1] for word in
                                        ("Wasm_3a_run", "Target_3a_code", reference)):
                raise ValueError(f"missing {name} statement in BendTT")
            checks[name] = statement[1]
    return claims, checks
