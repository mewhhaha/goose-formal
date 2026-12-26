"""Try automatic totality and Wasm proofs and record each first failure.

    python3 tools/try_proofs.py docs/proof-search.csv --out build/search

Input is a CSV with function and module columns. Other columns are ignored
so that a previous report can be run again. Output is diagnostic only.
"""

import argparse
import csv
from dataclasses import dataclass
import gc
import json
from multiprocessing import get_context
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.generated_proofs import command


@dataclass(frozen=True)
class Refusal:
    stage: str
    reason: str


def preflight(cli, source, requests, isolate=()):
    """Locate individual capture failures before asking for a whole batch.

    A single rejected Wasm body would otherwise abort the batch and force
    another compiler run. Every surviving request still goes through the
    ordinary extractor and verifier, with no reuse of these inputs.
    """
    goosew, _ = cli.compiler()
    options, _, ir = cli.checked_ir(goosew, source, 2)
    tables = json.loads(ir)
    if isolate:
        command = cli.extractor.command(len(ir))
        cli.run("make", "-s", command[0].relative_to(ROOT), f"GOOSEW={goosew}", cwd=ROOT)
    else:
        del ir
    paths = [Path(p).resolve() for p in tables["sources"]]
    lookup = cli.Selector(tables)
    with tempfile.TemporaryDirectory() as work:
        binary, summary = Path(work) / "Module.wasm", Path(work) / "Stats.json"
        cli.run(goosew, *options, source, "--wasm-stats", summary, "-o", binary)
        module = cli.layout(binary.read_bytes())
        indices = cli.checked_indices(tables, module, json.loads(summary.read_bytes()))
    failures = {}
    for request in requests:
        try:
            index = paths.index(request.module.resolve())
            captured = lookup.read(request.function, None, index)
            if captured.report is not None:
                raise ValueError(f"ends at an unproved call of {captured.reporter}")
            cli.decode(tables, captured, paths[index], indices, module)
            if request.function in isolate:
                # Read only this declaration to identify an extractor error.
                selector = captured.reading + str(captured.evidence["root"])
                result = subprocess.run([*command, request.function, selector], input=ir, capture_output=True)
                if result.returncode:
                    raise ValueError(result.stderr.decode(errors="replace").strip() or f"extractor exit {result.returncode}")
        except ValueError as error:
            failures[request.function] = str(error)
    return failures


def extract(cli, source, requests, isolate=()):
    failures = preflight(cli, source, requests, isolate) if len(requests) > 1 or isolate else {}
    # Release the compiler tables retained by exception tracebacks.
    gc.collect()
    selected = [r for r in requests if r.function not in failures]
    jobs = batch(cli, source, selected)
    for request in requests:
        if request.function in failures:
            yield request, Refusal("preflight", failures[request.function])
        else:
            yield next(jobs)


def batch(cli, source, requests):
    """Share compilation where possible. Isolate a rejected request."""
    if not requests:
        return
    try:
        extractions = cli.extract_many(source, requests, 2)
    except ValueError as error:
        if len(requests) == 1:
            yield requests[0], Refusal("extract", str(error))
            return
    else:
        gc.collect()
        yield from zip(requests, extractions, strict=True)
        return
    # Release the traceback and the compiler tables it holds before trying again.
    middle = len(requests) // 2
    yield from batch(cli, source, requests[:middle])
    yield from batch(cli, source, requests[middle:])


def attempt(cli, extraction, folder):
    """Keep the verifier's output and the full diagnostic for this request."""
    with (folder / "log").open("w") as log:
        os.dup2(log.fileno(), 1)
        os.dup2(log.fileno(), 2)
    try:
        cli.verify(*extraction, proofs=None, archive=folder)
    except ValueError as error:
        print(error, file=sys.stderr)
        cause = error.__cause__ or error
        (folder / "reason").write_text(str(cause))
        sys.exit(1)


def run(job, seconds):
    """Reclaim temporary files even if the worker has to be killed."""
    with tempfile.TemporaryDirectory() as scratch:
        def isolated():
            os.setsid()
            os.environ["TMPDIR"] = tempfile.tempdir = scratch
            job()

        return wait(get_context("fork").Process(target=isolated), seconds)


def wait(worker, seconds):
    """Stop the whole process group on timeout, including Bend and BendTT."""
    worker.start()
    try:
        worker.join(seconds)
        return worker.exitcode
    finally:
        if worker.exitcode is None or worker.exitcode < 0:
            try:
                os.killpg(worker.pid, signal.SIGKILL)
            except ProcessLookupError:
                if worker.is_alive():
                    worker.kill()  # Timed out before setsid.
            worker.join()
        worker.close()


def outcome(cli, folder, code):
    scripts = [p for name in ("PROOF.bend", "BACKEND.bend") for p in folder.glob("function-*/" + name)]
    size = sum(p.stat().st_size for p in scripts)
    if code is None:
        status, reason = "timeout", "inconclusive"
    elif code == 0 and list(folder.glob("function-*/receipt.json")):
        status, reason = "receipt", ""
    elif (folder / "reason").is_file():
        reason = (folder / "reason").read_text()
        status = "check" if scripts else "search"
    else:
        status, reason = "error", f"worker exited {code} without a result"
    return status, size, size > cli.LARGE_PROOF, reason


def main(args):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("input", type=Path)
    parser.add_argument("--out", type=Path, required=True, help="a new directory for the report, proofs and logs")
    parser.add_argument("--selfhost", type=Path,
                        default=Path(os.environ.get("SELFHOST", ROOT.parent / "goose-to-wasm/selfhost")))
    parser.add_argument("--seconds", type=int, default=120, help="per proof after extraction")
    parser.add_argument("--only", action="append", default=[], metavar="FUNCTION")
    parser.add_argument("--isolate", action="append", default=[], metavar="FUNCTION",
                        help="also screen this request with the Goose extractor before batching")
    options = parser.parse_args(args)
    if options.seconds < 1:
        parser.error("--seconds must be positive")
    cli = command()
    source = options.selfhost.resolve() / "main.goose"
    with options.input.open(newline="") as stream:
        reader = csv.DictReader(stream)
        if not {"function", "module"} <= set(reader.fieldnames or ()):
            parser.error("input needs function and module columns")
        requests = []
        for row in reader:
            name, module = row["function"], row["module"]
            if not name or not name.isidentifier() or not module:
                parser.error(f"invalid input row {reader.line_num}")
            path = Path(module)
            if path.is_absolute() or not (source.parent / path).resolve().is_relative_to(source.parent):
                parser.error(f"row {reader.line_num}: expected a module relative to and inside {source.parent}")
            if not options.only or name in options.only:
                requests.append(cli.Request(name, module=source.parent / path))
    names = {r.function for r in requests}
    if not requests or len(names) != len(requests) or set(options.only + options.isolate) - names:
        parser.error("expected unique function names and an entry for each selection")
    try:
        options.out.mkdir(parents=True)
    except FileExistsError:
        parser.error(f"{options.out} already exists, choose a new directory")
    cli.BUILD.mkdir(exist_ok=True)
    failed = False
    with (options.out / "report.csv").open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(["function", "module", "limit_seconds", "status", "bytes", "large", "reason"])
        jobs = extract(cli, source, requests, options.isolate)
        for i, (request, extraction) in enumerate(jobs, 1):
            if isinstance(extraction, Refusal):
                result = extraction.stage, 0, False, extraction.reason
            else:
                folder = options.out / request.function
                folder.mkdir()
                code = run(lambda: attempt(cli, extraction, folder), options.seconds)
                result = outcome(cli, folder, code)
            result = (*result[:3], result[3].replace("\r", "\n").partition("\n")[0][:240])
            failed |= result[0] != "receipt"
            writer.writerow([request.function, request.module.relative_to(source.parent), options.seconds, *result])
            output.flush()
            status, size, _, reason = result
            print(f"[{i}/{len(requests)}] {request.function} {status} ({size} bytes) {reason}".rstrip(), flush=True)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
