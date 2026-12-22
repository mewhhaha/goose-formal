"""Exercise the opt-in #159 consumers with separately proved ordinary -O2 groups."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def invoke(mode, script, *args, reject=None):
    env = os.environ.copy()
    env.pop("GOOXEDO_EXTRACTOR", None)
    if mode == "wtime":
        env["GOOXEDO_EXTRACTOR"] = mode
    result = subprocess.run([sys.executable, HERE / script, *args], env=env, capture_output=True, text=True)
    if reject:
        # The stage check prints successful inventory and projection steps first.
        credited = (result.stdout.strip() if script == "guarded_callers.py"
                    else "BendTT checked" in result.stdout or "changed outcomes" in result.stdout)
        if result.returncode != 1 or not result.stderr.rstrip().endswith("ValueError: " + reject) or credited:
            raise AssertionError((script, mode, result.returncode, result.stdout[-300:], result.stderr[-500:]))
        print(mode, script, "rejected", reject, flush=True)
    else:
        if result.returncode:
            raise AssertionError((script, mode, result.stderr[-1200:]))
        return result


def checked(pair, executable):
    path, expected = pair
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == expected
    archive = json.loads(data)
    assert archive["extractor_sha256"] == sha256((HERE.parent / "build" / executable).read_bytes()).hexdigest()
    return archive


def main(args):
    clang = checked(args.clang, "extract")
    wtime = checked(args.wtime, "extract-wtime")
    assert clang["extractor_sha256"] != wtime["extractor_sha256"]
    for key in ("ir_sha256", "wasm_sha256", "flags", "sources_sha256"):
        assert clang[key] == wtime[key]
    survey = "guarded_callers.py"
    mismatch = "module receipt mismatch for module extractor_sha256"
    invoke("wtime", survey, args.clang[0], reject=mismatch)
    invoke("clang", survey, args.wtime[0], "--replay", reject=mismatch)
    invoke("wtime", survey, args.wtime[0], reject="wtime module survey requires --replay")

    # Change only the member's extractor and rebind its outer file hash.
    # Keep the original module and its evidence immutable.
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        base = Path(args.clang[0]).resolve().parent
        archive = json.loads((base / "module.json").read_bytes())
        entry, = [f for f in archive["functions"] if f["function"] == "cc_run_reference"]
        name = f"function-{entry['root']}"
        for item in base.iterdir():
            if item.name not in (name, "module.json"):
                (folder / item.name).symlink_to(item)
        (folder / name).mkdir()
        for item in (base / name).iterdir():
            if item.name != "receipt.json":
                (folder / name / item.name).symlink_to(item)
        receipt = json.loads((base / name / "receipt.json").read_bytes())
        receipt["extractor_sha256"] = wtime["extractor_sha256"]
        data = json.dumps(receipt).encode()
        (folder / name / "receipt.json").write_bytes(data)
        entry["receipt_sha256"] = sha256(data).hexdigest()
        (folder / "module.json").write_text(json.dumps(archive))
        invoke("clang", survey, folder, reject="module receipt mismatch for member extractor_sha256")

    def stage(mode, pair, **kwargs):
        return invoke(mode, "stage_kind.py", pair[0], "--expect-manifest", pair[1],
                      "--checkout", args.checkout, "--page-wasm", args.page_wasm, **kwargs)

    stage("wtime", args.clang, reject=mismatch)
    for mode, pair, archive in (("clang", args.clang, clang), ("wtime", args.wtime, wtime)):
        full = mode == "wtime"
        result = invoke(mode, survey, pair[0], *(["--replay"] if full else []))
        report = json.loads(result.stdout)
        assert report["extractor_sha256"] == archive["extractor_sha256"]
        assert report["replay"] is full and ("Full module replay passed." in result.stderr) == full
        row, = [r for r in report["functions"] if r["function"] == "cc_run_reference"]
        assert row["root"] == 713264 and row["source_receipt"] and row["wasm_receipt"]
        assert row["full_replay"] is full
        print(mode, report["counts"], flush=True)
        result = stage(mode, pair)
        assert "BendTT checked stage witnesses" in result.stdout and result.stdout.count("changed outcomes") == 2
        print(mode, result.stdout, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    for mode in ("clang", "wtime"):
        parser.add_argument("--" + mode, nargs=2, metavar=("MODULE", "SHA256"), required=True)
    parser.add_argument("--checkout", required=True)
    parser.add_argument("--page-wasm", required=True)
    main(parser.parse_args())
