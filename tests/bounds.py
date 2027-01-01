"""Compare the control flow rule for bounds checks with labelled accesses.

With a selfhost folder and a C compiler as arguments, this also builds the
observed compiler and repeats the comparison after optimization.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from trusted import bounds, hoists


LOCAL = HERE.parents[1] / "goose-to-wasm/build/bin/goosew"
COMPILER = Path(os.environ.get("GOOSEW", LOCAL if LOCAL.is_file() else "goosew"))


def checked(source, *options):
    return json.loads(subprocess.check_output([COMPILER, *options, "-O2", "--check", "--dump-ir", source],
                                              stdin=subprocess.DEVNULL))


def verdicts(source, ir):
    """The label of each access and whether the rule accepts it."""
    labels = {i: m[1] for i, line in enumerate(source.read_text().splitlines(), 1)
              if (m := re.search(r"// (yes|no|kept)$", line))}
    accesses = []
    for n in ir["nodes"]:
        if n["kind"] not in (22, 23):
            continue
        token = ir["tokens"][n["token"]]
        if not ir["sources"][token["source"]].endswith(source.name):
            continue
        if n["kind"] == 23 and token["line"] not in labels:
            continue
        label = labels[token["line"]]
        n["flags"] |= bounds.PROVEN
        if label == "kept":
            n["flags"] ^= bounds.PROVEN
        accesses.append((token["line"], label, n["id"]))
    assert {line for line, _, _ in accesses} == labels.keys()
    accepted = bounds.collect(ir)
    return [(line, label, i in accepted) for line, label, i in accesses]


def compare(source, ir, form):
    results = verdicts(source, ir)
    wrong = [(line, label) for line, label, ok in results if label != "kept" and ok != (label == "yes")]
    assert not wrong, f"{form} code: lines with the wrong answer: {wrong}"
    print(f"Checked {len(results)} labelled accesses in {form} code.")


if __name__ == "__main__":
    cases = HERE / "bounds.goose"
    compare(cases, checked(cases, "--library"), "checked")
    program = HERE / "bounds_exits.goose"
    compare(program, checked(program), "checked")
    if len(sys.argv) > 1:
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            observer = hoists.build(Path(sys.argv[1]).resolve(), work, COMPILER, *(sys.argv[2:] or ["clang"]))
            compare(cases, hoists.observe(work, COMPILER, observer, cases, ["--library"])[0], "optimized")
