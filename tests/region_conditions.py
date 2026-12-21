"""Replay the archived region rank on concrete entry cases in BendTT."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_text())["functions"]
        member, = (f for f in members if f["function"] == "cc_region_width")
        folder /= f"function-{member['root']}"
    assert json.loads((folder / "capture.json").read_text())["function"] == "cc_region_width"
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        for file in folder.glob("*.bend"):
            shutil.copyfile(file, dest / file.name)
        shutil.copyfile(Path(__file__).with_name("RegionConditions.bend"), dest / "Cases.bend")
        subprocess.run(["bend", "Cases.bend", "--verdict"], cwd=dest, check=True)


if __name__ == "__main__":
    check(sys.argv[1])
