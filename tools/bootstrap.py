"""Cross-check a local Goose seed build against the verified compiler library."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile


# Uncompressed seed.c from goose-to-wasm 2ac92981326333b71a1e6b3c911c69171c149cca.
SEED = "3b355f158f27ec39bc903dbbeb362570d4fe795a68d451a73f079834d45057a3"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def inspect(stage, module):
    """Run only locally built executables. The archive supplies expected bytes."""
    report = json.loads((stage / "report.json").read_bytes())
    require(report["status"] == "passed" and report["fixed_point"] is True, "incomplete bootstrap")
    require(report["input_sha256"] == report["input_sha256_after"], "unstable build inputs")
    require(report["seed_c_sha256"] == digest((stage / "seed.c").read_bytes()) == SEED, "wrong seed")
    require(report["executable_sha256"] == digest((stage / "goosew").read_bytes()), "changed compiler")
    archive = json.loads(module.read_bytes())
    wasm = (module.parent / "Module.wasm").read_bytes()
    require(digest(wasm) == archive["wasm_sha256"], "changed library")
    require(archive["optimization"] == 2, "expected the -O2 compiler library")
    for path, expected in archive["sources_sha256"].items():
        require(digest(Path(path).read_bytes()) == expected, f"source changed: {path}")

    # This pinned build converges immediately. Reject later convergence so
    # a compiler change cannot silently change which generations we compare.
    generated = (stage / "compiler.c").read_bytes()
    require(generated == (stage / "next-generation.c").read_bytes(), "C generations differ")
    require(digest(generated) == report["generated_c_sha256"] == report["next_generation_c_sha256"]
            == report["executable_c_sha256"], "inconsistent C build hashes")
    with tempfile.TemporaryDirectory() as work:
        for name in ("seed", "goosew"):
            compiler = stage / name
            output = Path(work) / "generation.c"
            subprocess.run([compiler, "sources/main.goose", "--stdlib", "stdlib", "--target", "native",
                            "-O2", "-o", output], check=True, cwd=stage, stdout=subprocess.DEVNULL)
            require(output.read_bytes() == generated, f"{name} produced different native C")
            output.unlink()
            target = Path(work) / f"{name}.wasm"
            subprocess.run([compiler, "--stdlib", stage / "stdlib", "--library", "-O2", archive["source"],
                            "--wasm-stats", Path(work) / "stats.json", "-o", target],
                           check=True, cwd=stage, stdout=subprocess.DEVNULL)
            require(target.read_bytes() == wasm, f"{name} produced different Wasm")

    imports = subprocess.check_output(["node", "-e", """
const moduleBytes = require("node:fs").readFileSync(0);
const library = new WebAssembly.Module(moduleBytes);
console.log(JSON.stringify(WebAssembly.Module.imports(library)));
"""], input=wasm)
    # gp_ names mark candidates, not evidence that native substitution ran.
    providers = []
    for group in ("functions", "unproved"):
        for member in archive[group]:
            if member["function"].startswith("gp_"):
                providers.append(dict(function=member["function"], module=Path(member["module"]).name,
                                      line=member["line"], fallback_proof=group == "functions"))
    if not providers:
        raise ValueError("expected a selfhost coverage receipt")
    return dict(seed_c_sha256=SEED, generated_c_sha256=digest(generated), wasm_sha256=digest(wasm),
                seed_executable_sha256=digest((stage / "seed").read_bytes()),
                executable_sha256=report["executable_sha256"], cc_version=report["cc_version"],
                cc_target=report["cc_target"], imports=json.loads(imports), providers=providers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path, help="trusted local selfhost/bootstrap.py --verify output")
    parser.add_argument("module", type=Path, help="trusted local compiler coverage receipt")
    args = parser.parse_args()
    print(json.dumps(inspect(args.stage.resolve(), args.module.resolve()), indent=2))
