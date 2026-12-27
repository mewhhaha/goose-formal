"""Compare both native extractors on one compiler dump. This does not prove a body."""
import gc
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import extractor
from trusted import modulecheck
from trusted.capture import Selector


BINARIES = {"clang": ROOT / "build/extract", "wtime": ROOT / "build/extract-wtime"}


def invoke(backend, data, args):
    os.environ["GOOXEDO_EXTRACTOR"] = backend
    command = [*extractor.command(len(data)), *args]
    if command[0] != BINARIES[backend]:
        raise AssertionError(f"wrong {backend} executable")
    start = time.monotonic()
    result = subprocess.run(command, input=data, capture_output=True)
    print(f"{backend} took {time.monotonic() - start:.3f}s for {len(data)} input bytes", flush=True)
    return result.returncode, result.stdout, result.stderr


def compare(data, args, count):
    expected = invoke("clang", data, args)
    code, output, error = expected
    if count:
        models = output.split(b"\0")
        if code or error or len(models) != count or not all(models):
            raise AssertionError(f"unexpected Clang extraction for {count} requests, exit {code}, {error!r}")
    elif expected != (1, b"", b"gooxedo: no such top-level function in input module\n"):
        raise AssertionError("missing name did not reach the expected rejection")
    if invoke("wtime", data, args) != expected:
        raise AssertionError("extractor exit status, models or diagnostic differ")
    print(f"ir_sha256={sha256(data).hexdigest()} models_sha256={sha256(output).hexdigest()} bytes={len(output)}")


def main(tree):
    if len({sha256(p.read_bytes()).digest() for p in BINARIES.values()}) != 2:
        raise AssertionError("expected distinct extractor binaries")
    cli = runpy.run_path(str(ROOT / "gooxedo"))
    compiler, _ = cli["compiler"]()
    source = tree / "main.goose"
    requests = cli["read_plan"](ROOT / "examples/compiler.json", source)
    _, _, data = cli["checked_ir"](compiler, source, 2, hosted_pages=modulecheck.SELFHOST_PAGES)
    tables = json.loads(data)
    paths = [Path(p).resolve() for p in tables["sources"]]
    lookup = Selector(tables)
    args = []
    for item in requests:
        index = paths.index((item.module or source).resolve())
        root = lookup.select(item.function, item.params, index)
        # Use the same entry and callee readings as the compiler proof.
        # A known callee need not be readable inline in its caller.
        known = cli["known_roots"](tables, item.known)
        captured = lookup.read(item.function, item.params, index, item.general, known)
        parts = cli["known_parts"](tables, captured)
        args.extend([item.function, captured.reading + str(root["id"]) + "".join(parts)])
    # A refused reading may still have the checked tables in its traceback.
    # Release them before another reader allocates its copy of the input.
    del captured, lookup, tables
    gc.collect()
    compare(data, args, len(requests))
    print(f"All {len(requests)} planned models matched byte for byte.")
    _, _, sample = cli["checked_ir"](compiler, compiler.parent / "stdlib/binary.goose", 2)
    compare(sample, ["range_ok"], 1)
    compare(sample, ["no_such_function"], 0)
    print("Single-name selection and rejection matched.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
