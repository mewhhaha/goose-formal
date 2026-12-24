"""Find the entry condition under which a function cannot fail.

The search follows the captured source of the function and excludes every path
that ends in a fault, or in a call that breaks the callee's own condition. It
covers functions without loops and recursion. The conditions of the callees
come from the plan. Each result is a file for --contracts and for the plan.

The tool proves nothing. Read the condition before you use it, since it is an
assumption about every caller, and let gooxedo check that it is enough.

    python3 tools/find_condition.py --module codegen.goose --out DIR cg_frame ...
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from multiprocessing import get_context
import os
from pathlib import Path
import runpy
import signal
import sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import proof_conditions
from proof_paths import bounded
from trusted import modulecheck
from trusted.capture import Selector

SECONDS = 30


def callee_rules(plan, captured):
    """The entry conditions that the plan gives for the captured callees."""
    paths = {e["function"]: plan.parent / e["contracts"] for e in json.loads(plan.read_text()) if "contracts" in e}
    rules = []
    for name in dict.fromkeys(fn["function"] for fn in captured.evidence["functions"][1:]):
        for rule in json.loads(paths[name].read_text()) if name in paths else ():
            if rule["function"] == name:
                rules.append({key: rule[key] for key in ("function", "params", "requires") if key in rule})
    return rules


def main(args):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("function", nargs="+")
    parser.add_argument("--module", help="the source file that declares them, inside the selfhost folder")
    parser.add_argument("--out", type=Path, required=True, help="write FUNCTION.json into this folder")
    parser.add_argument("--plan", type=Path, default=ROOT / "examples/compiler.json")
    parser.add_argument("--selfhost", type=Path,
                        default=Path(os.environ.get("SELFHOST", ROOT.parent / "goose-to-wasm/selfhost")))
    options = parser.parse_args(args)
    cli = SimpleNamespace(**runpy.run_path(str(ROOT / "gooxedo")))
    source = (options.selfhost / "main.goose").resolve()
    goosew, _ = cli.compiler()
    _, _, ir = cli.checked_ir(goosew, source, 2, hosted_pages=modulecheck.SELFHOST_PAGES)
    tables = json.loads(ir)
    lookup = Selector(tables)
    module = [Path(name).resolve() for name in tables["sources"]].index(
        (options.selfhost / options.module).resolve() if options.module else source)
    options.out.mkdir(parents=True, exist_ok=True)

    def one(name):
        def late(*_):
            raise ValueError(f"no condition within {SECONDS} seconds")
        signal.signal(signal.SIGALRM, late)
        signal.alarm(SECONDS)
        try:
            captured = lookup.read(name, None, module)
            rules = callee_rules(options.plan, captured)
            found, dropped = bounded(lambda: proof_conditions.find("bend", cli.run, ROOT / "src", captured, rules))
        except ValueError as error:
            return f"{name}: {error}"
        finally:
            signal.alarm(0)
        if found is not True:
            rules = [{"function": name, "requires": found}, *rules]
        path = options.out / f"{name}.json"
        if rules:
            path.write_text(json.dumps(rules, indent=1) + "\n")
        text = f"{name}: " + ("cannot fail, no condition needed" if found is True else str(path))
        if dropped:
            text += "\n  stronger than needed, since a condition cannot say: " + "; ".join(sorted(set(dropped))[:3])
        return text

    global job
    job = one
    # Fork keeps the checked tables without a copy for each function.
    with ProcessPoolExecutor(min(4, len(options.function)), mp_context=get_context("fork")) as pool:
        for text in pool.map(call, options.function):
            print(text, flush=True)
    return 0


def call(name):
    return job(name)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
