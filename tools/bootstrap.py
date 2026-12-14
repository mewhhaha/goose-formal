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


def check_providers(stage, work, cc):
    source = Path(__file__).resolve().parents[1] / "tests/providers.c"
    probe = work / "providers"
    subprocess.run([cc, "-std=gnu11", "-O0", "-ffunction-sections", "-Wl,--gc-sections",
                    "-I", stage, source, "-lm", "-ldl", "-pthread", "-o", probe], check=True)
    result = subprocess.check_output([probe], cwd=work, timeout=30, text=True)
    require(result.strip() == "Native provider checks passed", "provider checks did not finish")
    return dict(source_sha256=digest(source.read_bytes()),
                cc_version=subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                passed=["growth", "files", "scheduling"])


def check_cache(stage, work, source, wasm):
    runs = []
    for jobs, state in ((1, "cold"), (4, "cold"), (4, "populated")):
        cache = work / f"cache-{jobs}"
        output = work / f"library-{jobs}-{state}.wasm"
        subprocess.run([stage / "goosew", "--no-daemon", "--stdlib", stage / "stdlib", "--library",
                        "-O2", source, "--jobs", str(jobs), "--cache-dir", cache, "-o", output],
                       check=True, cwd=stage, stdout=subprocess.DEVNULL)
        require(output.read_bytes() == wasm, f"library diverged with {jobs} jobs, {state} cache")
        artifact = cache / f"b_{digest(wasm)}.bin"
        require(artifact.read_bytes() == wasm, "cache publication differs from the library")
        runs.append(dict(jobs=jobs, cache=state))
    return runs


def inspect(stage, module, cc="clang"):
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
            subprocess.run([compiler, "--no-daemon", "sources/main.goose", "--stdlib", "stdlib", "--target", "native",
                            "-O2", "-o", output], check=True, cwd=stage, stdout=subprocess.DEVNULL)
            require(output.read_bytes() == generated, f"{name} produced different native C")
            output.unlink()
            target = Path(work) / f"{name}.wasm"
            subprocess.run([compiler, "--no-daemon", "--stdlib", stage / "stdlib", "--library", "-O2", archive["source"],
                            "--wasm-stats", Path(work) / "stats.json", "-o", target],
                           check=True, cwd=stage, stdout=subprocess.DEVNULL)
            require(target.read_bytes() == wasm, f"{name} produced different Wasm")
        native = check_providers(stage, Path(work), cc)
        builds = check_cache(stage, Path(work), archive["source"], wasm)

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
                cc_target=report["cc_target"], imports=json.loads(imports), providers=providers,
                native_tests=native, cache_builds=builds,
                fallback_proofs=sum(p["fallback_proof"] for p in providers), native_proofs=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path, help="trusted local selfhost/bootstrap.py --verify output")
    parser.add_argument("module", type=Path, help="trusted local compiler coverage receipt")
    parser.add_argument("--cc", default="clang", help="C compiler for the Linux runtime probe")
    args = parser.parse_args()
    print(json.dumps(inspect(args.stage.resolve(), args.module.resolve(), args.cc), indent=2))
