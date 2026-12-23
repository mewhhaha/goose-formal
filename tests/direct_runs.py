"""Load every script the gate starts by path, the way the gate starts it.

`python3 tests/x.py` puts only tests/ on the import path. The same file can
import fine from the repository root or from another test, so a missing path
otherwise shows only when a full run reaches that stage.
"""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CALL = re.compile(r"python3 ((?:tools|tests)/[\w-]+\.py)")
CHILD = re.compile(r"sys\.executable, ROOT / \"((?:tools|tests)/[\w-]+\.py)\"")
# Run the imports and the lines that set the import path, but none of the work.
LOAD = """import ast, os, sys
path = os.path.abspath(sys.argv[1])
sys.path[0] = os.path.dirname(path)
with open(path) as stream:
    text = stream.read()
tree = ast.parse(text, path)
def needed(node):
    source = ast.get_source_segment(text, node) or ""
    return (isinstance(node, (ast.Import, ast.ImportFrom))
            or isinstance(node, ast.Assign) and "__file__" in source
            or isinstance(node, (ast.Assign, ast.Expr)) and source.startswith("sys.path"))
tree.body = [node for node in tree.body if needed(node)]
exec(compile(tree, path, "exec"), {"__name__": "direct", "__file__": path})
"""


def scripts(root):
    files = [root / "Makefile", *sorted((root / "tools").glob("*.sh")),
             *sorted((root / ".github").rglob("*.yml"))]
    names = {name for file in files for name in CALL.findall(file.read_text())}
    for file in sorted((root / "tests").glob("*.py")):
        names.update(CHILD.findall(file.read_text()))
    return sorted(names)


def failure(root, name):
    """Return the last error line when a script can't be loaded on its own."""
    env = {key: value for key, value in os.environ.items() if key != "PYTHONPATH"}
    done = subprocess.run([sys.executable, "-c", LOAD, name], cwd=root, env=env, capture_output=True, text=True)
    return done.stderr.strip().splitlines()[-1] if done.returncode else None


class DirectRuns(unittest.TestCase):
    def test_missing_import_path(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "tests").mkdir()
            (root / "shared.py").touch()
            script = root / "tests/direct.py"
            script.write_text("import shared\n")
            self.assertIn("No module named 'shared'", failure(root, "tests/direct.py"))
            script.write_text("import sys\nfrom pathlib import Path\n"
                              "sys.path.insert(0, str(Path(__file__).resolve().parents[1]))\n"
                              "import shared\nraise SystemExit('ran the work')\n")
            self.assertIsNone(failure(root, "tests/direct.py"))

    def test_every_script_loads(self):
        names = scripts(ROOT)
        self.assertIn("tests/fixed_writers.py", names)
        self.assertIn("tools/manifest.py", names)
        for name in names:
            with self.subTest(name):
                self.assertIsNone(failure(ROOT, name))


if __name__ == "__main__":
    unittest.main()
