"""Read every planned function with the Goose extractor, without proving anything.

Two programs read each function: this extractor and the Python capture, which
tools/check_calls.py runs. A function that only one of them supports fails in
every shard that builds it, but only after the full run has started. This
gives no proof credit.

    python3 tools/check_readers.py [function ...]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import extractor
from trusted import modulecheck
from trusted.capture import Selector


def refused(read, functions):
    """Name every function that `read` refuses, with its reason.

    `read` returns the reason for refusing a whole group, or nothing. A refused
    group is halved until only the refused functions are left.
    """
    why = read(functions) if functions else None
    if why is None:
        return []
    if len(functions) == 1:
        return [(functions[0][0], why)]
    middle = len(functions) // 2
    with ThreadPoolExecutor(2) as pool:
        first, second = pool.map(lambda half: refused(read, half), (functions[:middle], functions[middle:]))
    # Functions that are only refused together must not pass.
    return first + second or [(f"{functions[0][0]} to {functions[-1][0]}", f"only refused together: {why}")]


def main(args):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("function", nargs="*", help="only read these functions")
    parser.add_argument("--plan", type=Path, default=ROOT / "examples/compiler.json")
    parser.add_argument("--selfhost", type=Path,
                        default=Path(os.environ.get("SELFHOST", ROOT.parent / "goose-to-wasm/selfhost")))
    options = parser.parse_args(args)
    cli = SimpleNamespace(**runpy.run_path(str(ROOT / "gooxedo")))
    source = (options.selfhost / "main.goose").resolve()
    requests = cli.read_plan(options.plan, source)
    unknown = set(options.function) - {r.function for r in requests}
    if unknown:
        parser.error(f"not in {options.plan}: {', '.join(sorted(unknown))}")
    if options.function:
        requests = [r for r in requests if r.function in options.function]

    goosew, _ = cli.compiler()
    _, _, ir = cli.checked_ir(goosew, source, 2, hosted_pages=modulecheck.SELFHOST_PAGES)
    command = extractor.command(len(ir))
    cli.run("make", "-s", command[0].relative_to(ROOT), f"GOOSEW={goosew}", cwd=ROOT)
    tables = json.loads(ir)
    lookup = Selector(tables)
    paths = [Path(name).resolve() for name in tables["sources"]]
    functions = []
    for request in requests:
        module = paths.index((request.module or source).resolve())
        root = str(lookup.select(request.function, request.params, module)["id"])
        try:
            captured = lookup.read(request.function, request.params, module, request.general,
                                   cli.known_roots(tables, request.known))
        except ValueError:
            captured = None  # tools/check_calls.py reports it.
        # As in gooxedo, a mark selects one of the two general readings.
        mark = "" if captured is None else captured.reading
        called = [] if captured is None else cli.known_parts(tables, captured)
        functions.append((request.function, mark + root + "".join(called)))

    def read(group):
        result = subprocess.run([*command, *(word for pair in group for word in pair)], input=ir, capture_output=True)
        if result.returncode:
            return result.stderr.decode(errors="replace").strip() or f"exit {result.returncode}"
        models = result.stdout.split(b"\0")
        return None if len(models) == len(group) and all(models) else "not one model per function"

    errors = refused(read, functions)
    if errors:
        print(f"{len(errors)} planned functions are refused by the Goose extractor\n"
              + "\n".join(f"{name}: {why}" for name, why in errors), file=sys.stderr)
        return 1
    print(f"The Goose extractor reads all {len(functions)} planned functions.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
