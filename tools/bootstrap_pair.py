"""One runner, two clean fixed points. No result from this pilot feeds the gate."""

import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
GOOSE = ROOT.parent / "goose-to-wasm"
STAGES = ("build-seed", "build-goose")
IDENTITY = ("seed_c_sha256", "input_sha256", "asset_sha256", "source_sha256", "stdlib_sha256",
            "cc_sha256", "cc_version", "cc_target", "profile_identity", "goose_optimization",
            "generated_c_sha256", "next_generation_c_sha256", "executable_c_sha256")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sampled_rss(session):
    """Sum concurrent resident pages of just this build, once per process."""
    total = count = 0
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            # Skip the parenthesized command, which may itself contain spaces.
            fields = path.read_bytes().rsplit(b") ", 1)[1].split()
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
        # /proc/PID/stat fields 6 (session) and 24 (resident pages).
        if int(fields[3]) == session:
            total += int(fields[21])
            count += 1
    return total * (os.sysconf("SC_PAGE_SIZE") // 1024), count


def measure(command, minimum):
    # A fresh Python process for each variant isolates RUSAGE_CHILDREN.
    start = time.monotonic()
    samples = peak = processes = 0
    with subprocess.Popen(command, cwd=GOOSE, start_new_session=True, stdin=subprocess.DEVNULL,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as child:
        while child.poll() is None:
            rss, count = sampled_rss(child.pid)
            peak = max(peak, rss)
            processes = max(processes, count)
            samples += 1
            try:
                child.wait(timeout=0.05)
            except subprocess.TimeoutExpired:
                pass
    elapsed = time.monotonic() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(f"wall={elapsed:.3f}s user={usage.ru_utime:.3f}s system={usage.ru_stime:.3f}s "
          f"largest_process={usage.ru_maxrss}KiB sampled_tree_peak={peak}KiB "
          f"samples={samples} max_concurrent_processes={processes}")
    require(child.returncode == 0, "bootstrap failed")
    require(peak > 0 and processes >= minimum, "incomplete RSS sampling")


def directory(mode):
    return Path(os.environ["RUNNER_TEMP"]) / ("cold-pair-" + mode)


def evidence(mode):
    build = directory(mode)
    report_path = build / "bootstrap/report.json"
    report = json.loads(report_path.read_bytes())
    metadata = json.loads((build / "toolchain.json").read_bytes())
    binary = build / "bin/goosew"
    require(report["status"] == "passed" and report["fixed_point"] is True
            and metadata["fixed_point"] is True and "reused_toolchain" not in report, "failed fixed point")
    require(report["input_sha256"] == report["input_sha256_after"]
            and all(sha(Path(p)) == value for p, value in report["input_sha256"].items()), "input mismatch")
    require(report["profile_identity"]["clang_major"] == 18 and report["profile_used"] is False
            and report["goose_optimization"] == report["requested_goose_optimization"] == 2, "wrong build profile")
    require(report["generated_c_sha256"] == report["next_generation_c_sha256"]
            == report["executable_c_sha256"], "different compiler generations")
    require(sha(binary) == metadata["compiler_sha256"] == report["executable_sha256"]
            and metadata["compiler"] == str(binary), "wrong installed binary")
    require(set(report["builds"]) == set(STAGES), "unexpected native stages")
    for stage in STAGES:
        row = report["builds"][stage]
        require("cache" not in row and row["profile_used"] is False
                and row.get("units", 1) == (3 if mode == "split" else 1), "wrong native build mode")
    require(all(row["exit_code"] == 0 for row in report["commands"]), "failed bootstrap command")
    files = [report_path, build / "toolchain.json", *sorted((build / "bin").rglob("*"))]
    inventory = {str(p.relative_to(build)): sha(p) for p in files if p.is_file()}
    digest = hashlib.sha256(json.dumps(inventory, sort_keys=True).encode()).hexdigest()
    return report, digest


def bootstrap(mode):
    dest = directory(mode)
    require(not dest.exists(), "bootstrap output already exists")
    args = ["python3", "scripts/bootstrap.py", "--verify", "--build-dir", str(dest)]
    if mode == "split":
        args.extend(["--jobs", "3"])
    # Two Python launchers and one or three program compilers.
    measure(args, 3 if mode == "serial" else 5)
    report, digest = evidence(mode)
    for row in report["commands"]:
        print(f"{row['name']} {row['seconds']:.3f}s")
    for stage, row in report["builds"].items():
        print(f"{stage} units={row.get('units', 1)} profile={row['profile_used']} C={row['c_sha256']}")
    print(f"{mode} fixed point verified, native SHA256 {report['executable_sha256']}")
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        print(f"digest={digest}", file=stream)


def compile_profile(binary, pages, dest):
    from trusted import modulecheck
    from trusted.layout import checked_indices, layout

    source = GOOSE / "selfhost/main.goose"
    dest.mkdir()
    stats, wasm = dest / "Stats.json", dest / "Module.wasm"
    started = time.monotonic()
    options = ["--library", "-O2", *modulecheck.hosted_flags(pages)]
    raw = subprocess.run([binary, *options, "--check", "--dump-ir", source],
                         capture_output=True, check=True).stdout
    checked = time.monotonic()
    subprocess.run([binary, *options, source, "--wasm-stats", stats, "-o", wasm],
                   capture_output=True, check=True)
    compiled = time.monotonic()
    data = wasm.read_bytes()
    validate = "if (!WebAssembly.validate(require('node:fs').readFileSync(0))) process.exit(1)"
    subprocess.run(["node", "-e", validate], input=data, capture_output=True, check=True)
    summary = json.loads(stats.read_bytes())
    bindings = checked_indices(json.loads(raw), layout(data), summary)
    print(f"{dest.name} checked={checked-started:.3f}s compiled={compiled-checked:.3f}s bindings={len(bindings)}")
    recorded = json.dumps([summary["function_names"], sorted(bindings.items())], sort_keys=True)
    return hashlib.sha256(raw).hexdigest(), sha(wasm), hashlib.sha256(recorded.encode()).hexdigest()


def smoke(binary, dest):
    require(not (ROOT / "build").exists(), "require a fresh extractor and proofs")
    env = dict(os.environ, GOOSEW=str(binary))

    def run(*args):
        return subprocess.run(args, cwd=ROOT, env=env, capture_output=True, check=True, text=True).stdout

    run("make", "build/extract", "CC=" + env["CC"])
    receipt = Path(run("make", "wasm").splitlines()[-1])
    require(json.loads(receipt.read_bytes())["goosew"]["sha256"] == sha(binary), "wrong smoke compiler")
    run("./gooxedo", "replay", receipt, "--require-current")
    shutil.move(ROOT / "build", dest / "smoke")
    print("range_ok Wasm proof and full replay passed")


def compare():
    from trusted import modulecheck

    previous = None
    # Use the same absolute compiler and stdlib paths for both sets of outputs.
    with tempfile.TemporaryDirectory(dir=ROOT.parent) as scratch:
        common = Path(scratch) / "bin"
        for mode in ("serial", "split"):
            report, digest = evidence(mode)
            require(digest == os.environ[mode.upper() + "_DIGEST"], "build evidence changed")
            build = directory(mode)
            shutil.copytree(build / "bin", common)
            binary = common / "goosew"
            require(sha(binary) == report["executable_sha256"], "changed comparison compiler")
            print(f"Checking {mode} outputs")
            current = {key: report[key] for key in IDENTITY}
            for label, pages in (("ordinary", None), ("hosted", modulecheck.SELFHOST_PAGES)):
                current[label] = compile_profile(binary, pages, build / label)
            smoke(binary, build)
            common.rename(Path(scratch) / mode)
            if previous is not None:
                require(previous == current, "inputs, generated C or checked IR/Wasm/bindings differ")
            previous = current
    for label in ("ordinary", "hosted"):
        print(label, "matched IR, Wasm and function binding digests", *previous[label])


if __name__ == "__main__":
    mode, = sys.argv[1:]
    if mode == "compare":
        compare()
    else:
        require(mode in ("serial", "split"), "unknown experiment")
        bootstrap(mode)
