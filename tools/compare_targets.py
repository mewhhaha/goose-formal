"""Compare the compiled side of all planned functions, and the tables that the replay check derives, with another checkout.

    python3 tools/compare_targets.py ../main [function ...]

GOOSEW and SELFHOST name the compiler and its sources, as for the tests. For
each function in examples/compiler.json, examples/agreed.json and examples/reported.json this decodes the Wasm code, the plan of
a procedure, the inputs and the call of the interpreter in both checkouts. It
compares the source program that each of the two readers gives. It
also runs the part of the replay check that derives the used fields, columns
and changes of each record from the captured source, which can refuse a proof
that was fine before. It proves nothing and takes about a minute. A change that
should only add functions leaves all of these as they are. A difference tells which older proofs to run
before a push. Changes of the machine itself or of the proof search don't show.
"""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

# Each checkout is read by its own code, in a process of its own.
READ = """
import json, os, sys, tempfile
from pathlib import Path
root, names = Path(sys.argv[1]), sys.argv[3:]
sys.path[:0] = [str(root / "tests"), str(root)]
import wasm_functions
from trusted import kernel
plans = [root / "examples" / name for name in ("compiler.json", "agreed.json", "reported.json") if (root / "examples" / name).is_file()]
plan = [r for path in plans for r in json.loads(path.read_text()) if not names or r["function"] in names]
source, gooxedo = Path(os.environ["SELFHOST"]).resolve() / "main.goose", wasm_functions.load_gooxedo()
with tempfile.TemporaryDirectory() as work:
    found = wasm_functions.decoded_functions(gooxedo, source, plan, Path(work))

def audited(capture, record):
    try:
        return kernel.projected_fields(capture, record)
    except ValueError as error:
        return str(error)

requests = [r for path in plans for r in gooxedo.read_plan(path, source) if not names or r.function in names]
records = {}
programs = {}
for request, (model, captured, _, _) in zip(requests, gooxedo.extract_many(source, requests, 2), strict=True):
    capture = json.loads(json.dumps(captured.evidence))
    records[request.function] = [audited(capture, record) for record in kernel.projected_records(capture["functions"][0])]
    programs[request.function] = [repr(sorted(captured.modules().items())), repr(model)]
for f in found:
    f["records in the replay check"] = records[f["name"]]
    f["source program"], f["source program of the Goose reader"] = programs[f["name"]]
Path(sys.argv[2]).write_text(json.dumps({f["name"]: f for f in found}, sort_keys=True))
"""


def main(other, *names):
    roots = Path(__file__).resolve().parents[1], Path(other).resolve()
    with tempfile.TemporaryDirectory() as work:
        files = [Path(work) / f"{i}.json" for i in range(2)]
        # Neither checkout may import the other one.
        runs = [subprocess.Popen([sys.executable, "-c", READ, root, file, *names], cwd=root, stdout=subprocess.DEVNULL)
                for root, file in zip(roots, files)]
        if any([run.wait() for run in runs]):
            raise SystemExit("could not read all planned functions")
        here, there = (json.loads(file.read_text()) for file in files)
    changed = {name: [key for key in here[name] if here[name][key] != there[name].get(key)]
               for name in here if name in there and here[name] != there[name]}
    for name, keys in changed.items():
        print(f"{name}: other {', '.join(keys)}")
    print(f"Compared {len(here.keys() & there.keys())} functions, {len(changed)} differ, "
          f"{len(here.keys() - there.keys())} are new, {len(there.keys() - here.keys())} are gone.")
    return bool(changed)


if __name__ == "__main__":
    if len(sys.argv) < 2 or not {"GOOSEW", "SELFHOST"} <= os.environ.keys():
        raise SystemExit(__doc__)
    sys.exit(main(*sys.argv[1:]))
