"""Write the proof files of every planned function without checking them, and compare two checkouts.

    python3 tools/generated_proofs.py --out new.json
    python3 tools/generated_proofs.py --out new.json --base old.json --check

A change of the proof search can break a proof that nobody looked at. This
takes several minutes for the whole plan. It fails if a proof can't be
generated, and lists the functions whose files differ from those of the base.
With --check it proves these again and runs their engine tests, as the
regression shards do. The digests decide nothing about a proof. They are only
as good as the base, which has to be a commit whose proofs all passed.
"""

import argparse
from collections import Counter
import gc
import hashlib
import importlib.machinery
import importlib.util
import json
from multiprocessing import get_context
import os
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))


def command():
    """Load the proof command, which has no suffix."""
    loader = importlib.machinery.SourceFileLoader("gooxedo", str(ROOT / "gooxedo"))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader("gooxedo", loader))
    sys.modules["gooxedo"] = module
    loader.exec_module(module)
    return module


def generate(job):
    """The digest of a function's proof files, or why there are none."""
    request, (model, captured, target, receipt) = JOBS[job]
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        try:
            GOOXEDO.prepare(folder, model, captured, target, receipt, request.proofs, request.contracts, GOOXEDO.FORMAT)
        except Exception as error:
            # A mistake of the search in one function must not hide the others.
            reason = str(error).splitlines()[0] if isinstance(error, ValueError) else repr(error)
            return request.function, None, reason
        found = hashlib.sha256()
        for path in sorted(folder.rglob("*.bend")):
            found.update(f"{path.relative_to(folder)}\0{hashlib.sha256(path.read_bytes()).hexdigest()}\n".encode())
        return request.function, found.hexdigest(), None


def main(args):
    global GOOXEDO, JOBS
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--plan", type=Path, default=ROOT / "examples/compiler.json")
    parser.add_argument("--source", type=Path, default=Path(os.environ.get("SELFHOST", ROOT.parent / "goose-to-wasm/selfhost")) / "main.goose")
    parser.add_argument("--only", action="append", metavar="FUNCTION")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--base", type=Path, help="digests of another checkout")
    parser.add_argument("--check", action="store_true", help="prove and run every function that differs from the base")
    options = parser.parse_args(args)
    if options.check and (not options.base or options.plan != parser.get_default("plan")):
        parser.error("--check needs --base and the plan of the compiler")
    GOOXEDO = command()
    source = options.source.resolve()
    requests = [r for r in GOOXEDO.read_plan(options.plan.resolve(), source) if not options.only or r.function in options.only]
    JOBS = list(zip(requests, GOOXEDO.extract_many(source, requests, 2), strict=True))
    # The workers share the extracted program. Each proof gets a worker of
    # its own, so that nothing piles up.
    gc.freeze()
    gc.set_threshold(200_000, 20, 100)
    with get_context("fork").Pool(options.jobs, maxtasksperchild=1) as pool:
        results = []
        for result in pool.imap_unordered(generate, range(len(JOBS)), chunksize=1):
            results.append(result)
            if len(results) % 50 == 0:
                print(f"{len(results)} of {len(JOBS)}", file=sys.stderr, flush=True)
    repeated = [name for name, n in Counter(name for name, _, _ in results).items() if n > 1]
    if repeated:
        raise SystemExit(f"planned more than once: {sorted(repeated)}")
    digests = {name: found for name, found, _ in sorted(results)}
    if options.out:
        options.out.write_text(json.dumps(digests, indent=1) + "\n")
    failed = [f"{name}: {reason}" for name, _, reason in sorted(results) if reason]
    print(f"Wrote the proof files of {len(results) - len(failed)} functions.")
    if options.base:
        base = json.loads(options.base.read_text())
        # In the order of the plan, as a batch wants them.
        changed = [r.function for r in requests if digests[r.function] and base.get(r.function) != digests[r.function]]
        print(f"{len(changed)} differ from the base and have to be proved again: {' '.join(changed)}")
    if failed:
        raise SystemExit(f"{len(failed)} proofs can't be generated:\n" + "\n".join(failed))
    if options.check and changed:
        sys.path.insert(0, str(ROOT / "tests"))
        import check
        check.configure(os.environ.get("GOOSEW", "goosew"), str(source.parent))
        with tempfile.TemporaryDirectory() as work:
            check.compiler_examples(Path(work), changed)


if __name__ == "__main__":
    main(sys.argv[1:])
