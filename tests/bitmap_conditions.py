"""Check the archived bitmap entry rules on concrete pairs of u64 arrays."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SCANS = ("life_next_live", "life_next_holder", "life_next_local_holder")
SECOND_GROUP = [0] * 64 + [1]
# Pin both arrays independently. A set bit after the last in-bounds word
# must be rejected even when all the earlier summary bits are correct.
CASES = (
    ("empty", [], [], 0, True),
    ("empty_word", [0], [0], 0, True),
    ("partial", [0, 3], [2], 63, True),
    ("multiple", SECOND_GROUP, [0, 1], 4095, True),
    ("missing", [0, 3], [0], 63, False),
    ("stale", [0, 3], [3], 63, False),
    ("padding", [0, 3], [6], 63, False),
    ("missing_group", SECOND_GROUP, [0], 0, False),
    ("extra_group", [1], [1, 0], 0, False),
    ("last_padding", SECOND_GROUP, [0, 3], 4096, False),
)


def rows(words):
    return "[" + ",".join(f"[{word}n]" for word in words) + "]"


def check_member(folder, name):
    assert json.loads((folder / "capture.json").read_text())["function"] == name
    source = """import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Requires.bend as R
"""
    for case, data, summary, after, expected in CASES:
        source += f"""
def {case}() ->
  {{G.eval(R.entry(),C.inputs({rows(data)},{rows(summary)},{after}n),S.Exact{{}}) ==
   S.bit({expected}{{}}) : S.Value}}:
  {{==}}
"""
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for module in ("Signed", "Bits", "Semantics", "Goose", "Contracts", "Capture", "Requires"):
            shutil.copyfile(folder / f"{module}.bend", dest / f"{module}.bend")
        (dest / "Cases.bend").write_text(source)
        subprocess.run(["bend", "Cases.bend", "--verdict"], cwd=dest, check=True)


def check(path):
    module = Path(path)
    if module.is_dir():
        module /= "module.json"
    roots = {f["function"]: f["root"] for f in json.loads(module.read_text())["functions"]}
    for name in SCANS:
        check_member(module.parent / f"function-{roots[name]}", name)
    print(f"BendTT checked {len(CASES)} valid and invalid bitmap inputs for each of the three scans")


if __name__ == "__main__":
    check(sys.argv[1])
