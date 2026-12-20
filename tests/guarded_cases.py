"""Check guarded scan and selected element witnesses on their archived projections."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def check(path, name="cc_self_relative_image"):
    cases = {"cc_self_relative_image": "GuardCases.bend", "cc_self_run": "RunCases.bend"}[name]
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_text())["functions"]
        member, = (f for f in members if f["function"] == name)
        folder /= f"function-{member['root']}"
    if json.loads((folder / "capture.json").read_text())["function"] != name:
        raise ValueError(f"expected a {name} capture")
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for file in folder.glob("*.bend"):
            shutil.copyfile(file, dest / file.name)
        shutil.copyfile(Path(__file__).with_name(cases), dest / "Cases.bend")
        subprocess.run(["bend", "Cases.bend", "--verdict"], cwd=dest, check=True)


if __name__ == "__main__":
    check(*sys.argv[1:])
