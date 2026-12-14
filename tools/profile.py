"""Profile real proof stages independently on Linux. Run from the repository root."""

import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
CLI = ROOT / "gooxedo"


def measure(name, stage, command, size=0, data=b""):
    # wait4 reports the largest process, not the sum of resident pages
    # of the parent and all of its children. Each sample has a new PID.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err, tempfile.TemporaryFile() as inp:
        inp.write(data)
        inp.seek(0)
        start = time.monotonic()
        with subprocess.Popen(command, stdin=inp, stdout=out, stderr=err) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.monotonic() - start
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read().decode(), err.read().decode()
    if child.returncode:
        raise RuntimeError(f"{name} {stage} failed\n{stdout}{stderr}")
    result = dict(name=name, stage=stage, seconds=round(elapsed, 3),
                  cpu_seconds=round(usage.ru_utime + usage.ru_stime, 3),
                  max_rss_kib=usage.ru_maxrss, input_bytes=size)
    return result, stdout.splitlines(), stderr.splitlines()


def emit(sample, **extra):
    print(json.dumps({**sample, **extra}), flush=True)


def extract(source, plan):
    cli = runpy.run_path(str(CLI))
    requests = cli["read_plan"](plan.resolve(), source.resolve())
    results = cli["extract_many"](source.resolve(), requests, 2)
    print(sum(len(model) + len(capture.rows_json().encode()) for model, capture, _, _ in results)
          + len(results[0][2][1]))


def benchmark(name, source, plan, scratch):
    sample, output, _ = measure(name, "extract", [sys.executable, __file__, "--extract", source, plan],
                                source.stat().st_size)
    emit(sample, output_bytes=int(output[-1]))
    batch = [CLI, "batch", source, plan, "--wasm", "-O2"]
    previous = None
    pin = None
    for stage in ("cold", "resume"):
        args = ["--checkpoint"] if pin is None else ["--resume", pin]
        sample, output, log = measure(name, stage, batch + args, source.stat().st_size)
        paths = [Path(line) for line in output if line.endswith("/receipt.json")]
        records = [path.read_bytes() for path in paths]
        if len(records) != len(json.loads(plan.read_text())):
            raise ValueError("incomplete batch")
        pins = [line.split()[1] for line in log if line.startswith("Checkpoint ")]
        hits = sum(line.startswith("Rechecked checkpoint proof") for line in log)
        if len(pins) != len(paths) or (previous is not None and (hits != len(paths) or previous != records)):
            raise ValueError(f"{stage} failed to reproduce every proof\n{log}")
        pin = pins[-1]
        previous = records
        size = sum(f.stat().st_size for p in paths for f in p.parent.iterdir() if f.is_file())
        emit(sample, output_bytes=size, rechecked=hits)
    for path in paths:
        name = json.loads(path.read_text())["function"]
        folder = path.parent
        proof = folder / "Proof.bendtt"
        book = scratch / f"{name}.bendtt"
        size = sum(f.stat().st_size for f in folder.glob("*.bend"))
        sample, _, _ = measure(name, "elaborate", ["bend", folder / "Verify.bend", "-o", book], size)
        if book.read_bytes() != proof.read_bytes():
            raise ValueError(f"{name} export differs from verified input")
        emit(sample, output_bytes=book.stat().st_size)
        from trusted.kernel import kernel_path, VERDICT
        sample, verdict, _ = measure(name, "kernel", [kernel_path(), book], book.stat().st_size)
        if verdict != [VERDICT]:
            raise ValueError(f"{name} failed kernel verification")
        emit(sample)
        data = b""
        if name == "read_name":
            offsets = [-(2**63), -1, *range(18), 2**31, 2**47 - 1, 2**53 + 1, 2**63 - 1]
            data = json.dumps({"offsets": list(map(str, offsets)),
                               "bytes": [0, 255, 17, 128, 1, 0, 42, 63, 254, 127, 91, 13, 10, 32, 192, 7]}).encode()
        sample, _, _ = measure(name, "runtime", ["node", ROOT / "tests/wasm.mjs", folder],
                               (folder / "Module.wasm").stat().st_size, data)
        emit(sample)
        size = sum(f.stat().st_size for f in folder.iterdir() if f.is_file())
        for stage, args in [("standalone", ["--kernel-only"]), ("full", [])]:
            sample, _, _ = measure(name, stage, [CLI, "replay", path, *args], size)
            emit(sample)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extract", nargs=2, type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--only", choices=("read", "compiler"), help="measure just one of the batches")
    parser.add_argument("--selfhost", type=Path, default=ROOT.parent / "goose-to-wasm/selfhost")
    parser.add_argument("--binary", type=Path, default=ROOT.parent / "goose-to-wasm/build/bin/stdlib/binary.goose")
    args = parser.parse_args()
    if args.extract:
        return extract(*args.extract)
    os.environ.update(GOOXEDO_JOBS="1", LEAN_STACK_SIZE_KB="4194304")
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
        scratch = Path(directory)
        os.environ["TMPDIR"] = directory
        for name, source, functions in [
            ("compiler", args.selfhost / "main.goose", {("wa_load", None), ("node_extra_slot", None)}),
            ("read", args.binary, {("read_name", "const u8[:],i64,i64")}),
        ]:
            if args.only and args.only != name:
                continue
            original = ROOT / "examples" / f"{name}.json"
            items = []
            for item in json.loads(original.read_text()):
                if (item["function"], item.get("params")) in functions:
                    for field in ("proofs", "contracts"):
                        if field in item:
                            item[field] = str(original.parent / item[field])
                    items.append(item)
            if len(items) != len(functions):
                raise ValueError("profile plan changed")
            plan = scratch / f"{name}.json"
            plan.write_text(json.dumps(items))
            benchmark(name, source, plan, scratch)


if __name__ == "__main__":
    main()
