"""Check which tests a change starts, without a proof toolchain."""

import json
import os
import subprocess
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]
import ci_regression
from tools import ci_affected as ci, ci_compiler, ci_gate

FILES = {
    "tests/check.py": '''
import json
from pathlib import Path
ROOT = Path(__file__)
LIMIT = 3
COMPILER_CASES = (
    *((name, several, name) for name in ("two", "four")),
    ("one", extra),
    ("four", extra, 2),
)


def helper(path):
    return LIMIT


def compiler_runtime(name, folder):
    import always
    if name in always.NAMES:
        always.check(folder)
    elif name == "one":
        import first
        first.check(helper(folder))
    elif name in ("two", "three") or name.startswith("t"):
        import second
        second.check(folder)
    else:
        run("node", ROOT / "tests/engine.mjs")


def configure(tool):
    pass


def compiler_examples(work, only=None):
    for name in only:
        compiler_runtime(name, work)
    for name, check in COMPILER_CASES:
        check(name)
    if only is None:
        import last


def several(name):
    import fourth


def extra(work, folder):
    import third


def group(work):
    helper(ROOT / "tests/cases")
    helper("driver")


def other(work):
    pass


if __name__ == "__main__":
    group(other)
''',
    "tests/always.py": "NAMES = ()",
    "tests/first.py": "import deep\nfrom json import loads",
    "tests/deep.py": 'import check\ncheck.helper\nDATA = "Deep.bend"',
    "tests/Deep.bend": "import ./Deeper.bend as D",
    "tests/Deeper.bend": "",
    "tests/second.py": 'def f(kind):\n    return HERE / f"{kind}_second.mjs"',
    "tests/a_second.mjs": "import './engine.mjs'",
    "tests/engine.mjs": "",
    "tests/third.py": "HERE.with_suffix('.goose')",
    "tests/third.goose": "",
    "tests/fourth.py": "",
    "tests/last.py": "",
    "tests/driver.goose": "import module;",
    "tests/module.goose": "",
    "tests/cases/One.bend": "",
    "tests/unused.py": "",
}
ROOTS = ci.checks({"regression-group": ["group"], "regression-other": ["other"]}, ["one", "two", "four"])


def affected(**changes):
    after = {path: text for path, text in (FILES | changes).items() if text is not None}
    return ci.affected(ci.Tests(FILES, FILES.__getitem__), ci.Tests(after, after.__getitem__), ROOTS)


class Inputs(unittest.TestCase):
    def test_changes_start_only_what_reads_them(self):
        everything = {"compiler", "regression-group", "regression-other", "regression-interfaces", "regression-machine",
                      "example one", "example two", "example four"}
        for path, expected in {
                "tests/always.py": {"example one", "example two", "example four"},
                "tests/first.py": {"example one"},
                "tests/Deeper.bend": {"example one"},
                "tests/third.py": {"example one", "example four"},
                "tests/third.goose": {"example one", "example four"},
                "tests/fourth.py": {"example two", "example four"},
                "tests/second.py": {"example two"},
                "tests/a_second.mjs": {"example two"},
                "tests/engine.mjs": {"example two", "example four"},
                "tests/cases/One.bend": {"regression-group"},
                "tests/driver.goose": {"regression-group"},
                "tests/module.goose": {"regression-group"},
                "tests/last.py": set(),
                "tests/unused.py": set()}.items():
            with self.subTest(path):
                self.assertEqual(affected(**{path: "1 # changed"}), expected)
                self.assertEqual(affected(**{path: None}), expected)
        # A new file counts once something can find it.
        self.assertEqual(affected(**{"tests/new.py": ""}), set())
        self.assertEqual(affected(**{"tests/b_second.mjs": ""}), {"example two"})
        self.assertEqual(affected(**{"tests/cases/Two.bend": ""}), {"regression-group"})
        # It may also hide a module of Python.
        self.assertEqual(affected(**{"tests/json.py": ""}), everything)

    def test_parts_of_the_main_file(self):
        def edit(before, after):
            text = FILES["tests/check.py"]
            self.assertEqual(text.count(before), 1)
            return affected(**{"tests/check.py": text.replace(before, after)})

        self.assertEqual(edit("first.check(", "first.test("), {"example one"})
        self.assertEqual(edit('"three")', '"three", "four")'), {"example four"})
        self.assertEqual(edit("    else:\n", '    elif name == "new":\n        import first\n    else:\n'), set())
        self.assertEqual(edit("LIMIT = 3", "LIMIT = 4"), {"example one", "regression-group"})
        self.assertEqual(edit("def other(work):\n    pass", "def other(work):\n    helper(0)"), {"regression-other"})
        self.assertEqual(edit("    for name in only", "    for name in sorted(only)"), {"example one", "example two", "example four"})
        self.assertEqual(edit('("four", extra, 2)', '("four", extra, 3)'), {"example four"})
        self.assertEqual(edit("def configure(tool):\n    pass", "def configure(tool):\n    return"), set(ROOTS) - {
            "compiler", "regression-interfaces", "regression-machine"})
        self.assertEqual(edit("    group(other)", "    group(None)"), set(ROOTS))
        self.assertEqual(len(edit("import json", "import json, os")), len(ROOTS))

    def test_every_check_of_this_tree_has_inputs(self):
        tests, roots = ci.here(), ci.plan()
        self.assertEqual({name for name in roots if not name.startswith(ci.EXAMPLE)},
                         {"compiler", *ci_gate.COMMANDS, *ci_regression.GROUPS})
        for name, root in roots.items():
            for item in (*root.get("files", ()), *root.get("functions", ())):
                self.assertIn(item, tests.files | tests.definitions.keys(), name)
        # Most tests belong to a few functions. If this fails, a new reference
        # made nearly every file an input of every check.
        sizes = sorted(len(tests.inputs(**root)) for name, root in roots.items() if name.startswith(ci.EXAMPLE))
        self.assertLess(sizes[len(sizes) // 2], len(tests.files) // 4)


    def test_readiness_finds_the_plan(self):
        # tools/ci_incremental.py starts without the folder of the tests.
        program = f"import sys; sys.path[0] = {str(ci.ROOT)!r}; from tools import ci_affected; print(len(ci_affected.plan()))"
        env = {key: value for key, value in os.environ.items() if key != "PYTHONPATH"}
        count = subprocess.check_output([sys.executable, "-c", program], cwd="/", env=env, text=True)
        self.assertEqual(int(count), len(ci.plan()))


class Jobs(unittest.TestCase):
    def jobs(self, chosen, size="few"):
        env = dict(CI_JOBS=size, **({} if chosen is None else {"CI_SELECTION": json.dumps(chosen)}))
        with patch.dict(os.environ, env), patch.multiple(ci_compiler, SHARDS=3 if size == "few" else 12,
                                                          EXAMPLES=2 if size == "few" else 1):
            return ci_gate.jobs("compiler"), ci_gate.jobs("regression"), ci_gate.assignments("regression")

    def test_full_runs(self):
        for size, count in (("few", 3 + 5 + 6), ("many", 12 + 10 + 12)):
            proofs, others, work = self.jobs(None, size)
            self.assertEqual(len(proofs) + len(others), count)
            self.assertCountEqual([shard for group in others.values() for shard in group], work)

    def test_selected_jobs(self):
        names = [row["function"] for row in json.loads(ci_regression.check.COMPILER_PLAN.read_bytes())]
        proofs, others, work = self.jobs(dict(compiler=False, regression=["regression-rows", "regression-interfaces"],
                                              examples=names[3:5]))
        self.assertEqual(proofs, {})
        self.assertEqual(others, {"regression-library": ["regression-rows"], "regression-machine": ["regression-interfaces"],
                                  "regression-examples-1": ["regression-examples-1"]})
        self.assertEqual(work["regression-examples-1"]["roots"], names[3:5])
        self.assertEqual(self.jobs(dict(compiler=False, regression=[], examples=[]))[:2], ({}, {}))
        _, others, work = self.jobs(dict(compiler=True, regression=[], examples=names))
        self.assertEqual(len(others), 6)
        self.assertCountEqual([name for shard in work.values() for name in shard["roots"]], names)

    def test_wrong_selections(self):
        for wrong in (dict(compiler=False, regression=[]), dict(compiler=0, regression=[], examples=[]),
                      dict(compiler=False, regression=["regression-new"], examples=[]),
                      dict(compiler=False, regression=[], examples=["no_such_function"]),
                      dict(compiler=False, regression=["regression-core"] * 2, examples=[])):
            with self.subTest(wrong), self.assertRaises(ValueError):
                self.jobs(wrong)


class Watch(unittest.TestCase):
    def test_unknown_reads_fail(self):
        with tempfile.TemporaryDirectory() as work, patch.object(ci, "ROOT", Path(work)):
            for path, text in FILES.items():
                (ci.ROOT / path).parent.mkdir(parents=True, exist_ok=True)
                (ci.ROOT / path).write_text(text or " ")
            probe = ci.ROOT / "tests/unused.py"
            os.utime(probe, ns=(0, probe.stat().st_mtime_ns))
            probe.read_text()
            if not probe.stat().st_atime_ns:
                self.skipTest("this disk doesn't note when a file was read")
            with ci.watch([ROOTS["example one"]]):
                (ci.ROOT / "tests/Deep.bend").read_text()
            with self.assertRaisesRegex(ValueError, "reads tests/third.py, tests/unused.py"):
                with ci.watch([ROOTS["example two"]]):
                    (ci.ROOT / "tests/engine.mjs").read_text()
                    probe.read_text()
                    (ci.ROOT / "tests/third.py").read_text()


if __name__ == "__main__":
    unittest.main()
