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


def audit_encoding(kernel, module, target):
    # Reconstruct the expected kernel statement from the actual byte span.
    # This never consults the decoded instructions or the Bend source.
    start, end = target["instruction_offset"], target["end_offset"]
    if not 0 <= start < end <= len(module):
        raise ValueError("invalid Wasm instruction span")
    data = module[start:end]

    def nat(v):
        return "(.Succ, (" * v + "(.Zero, ())" + ", ()))" * v

    deep = "".join("(.Con, (" + nat(v) + ", (" for v in data)
    deep += "(.Nil, ())" + ", ())))" * len(data)
    statement = "Target_3a_encoding : {(Encode_3a_bytes Target_3a_code) == "
    if statement + deep + " : (List -.Q2 -Nat)} =" not in kernel.splitlines():
        raise ValueError("Wasm instructions differ from the BendTT encoding theorem")
    return digest(data)


def audit(folder, target=None):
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
    checks = {}
    for name in ("translation", "preservation"):
        statement = re.search(rf"^{name} : (.+) =$", kernel, re.M)
        if not statement or not all(word in statement[1] for word in
                                    ("Model_3a_run", "Goose_3a_eval", "Capture_3a_tree")):
            raise ValueError(f"missing {name} statement in BendTT")
        checks[name] = statement[1]
    if target is not None:
        module = (folder / "Module.wasm").read_bytes()
        checks["encoded_instructions_sha256"] = audit_encoding(kernel, module, target)
        for name, reference in [("execution", "Goose_3a_eval"), ("compiled", "Model_3a_run")]:
            statement = re.search(rf"^Target_3a_{name} : (.+) =$", kernel, re.M)
            if not statement or not all(word in statement[1] for word in
                                        ("Wasm_3a_run", "Target_3a_code", reference)):
                raise ValueError(f"missing {name} statement in BendTT")
            checks[name] = statement[1]
    return claims, checks
