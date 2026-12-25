"""Exercise both coverage schedules with inert git and python3 commands."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "tools/ci_serial.sh"
MODES = ("coverage", "parallel-coverage")
BASE = "a" * 40

# Capture each argv unambiguously, including report paths containing spaces.
# The parallel checks have to start before any of them can finish.
STUB = r"""#!/usr/bin/env bash
set -euo pipefail
if [[ ${0##*/} == git ]]; then
    stage=base-plan
else
    stage=$2
fi
printf '%s\0' "${0##*/}" "$@" > "$stage.argv"
echo "$stage" >> order
case "$stage" in
    coverage-queue|specializations)
        if [[ $MODE == parallel-coverage ]]; then
            until [[ -s coverage-queue.argv && -s specializations.argv ]]; do
                if (( SECONDS >= 4 )); then exit 99; fi
                sleep 0.01
            done
        fi
        ;;
esac
echo "$stage" >> finished
if [[ $stage == "$FAIL" ]]; then exit 17; fi
echo "$stage"
"""


class Coverage(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ("git", "python3"):
            shim = self.root / name
            shim.write_text(STUB)
            shim.chmod(0o700)
        self.env = dict(PATH=f"{self.root}:{os.environ['PATH']}", BASE=BASE, FAIL="")
        self.report = self.root / "module report/compiler-check.json"
        module = str(self.report.with_name("module.json"))
        manifest = "build/ci/manifest.json"
        self.commands = {
            "base-plan": ["git", "show", BASE + ":examples/compiler.json"],
            "coverage": ["tools/ci-coverage.py", str(self.report), manifest, "build/ci/base-plan.json"],
            "milestones": ["tools/milestones.py", manifest, "--through", "M6"],
            "coverage-queue": ["tools/coverage_queue.py", manifest, module],
            "compiler-negatives": ["tests/compiler.py", str(self.report)],
            "specializations": ["tests/specializations.py", manifest, module],
        }

    def check_mode(self, mode, fail=""):
        work = self.root / f"{mode}-{fail}"
        (work / "build/ci").mkdir(parents=True)
        env = dict(self.env, MODE=mode, FAIL=fail)
        result = subprocess.run(["bash", SCRIPT, mode, self.report], env=env, cwd=work,
                                capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 17 if fail else 0, result.stderr)
        # The final job runs the negative checks itself, beside its replay.
        expected = [name for name in self.commands if mode == "coverage" or name != "compiler-negatives"]
        if fail and (mode == "coverage" or fail in expected[:3]):
            expected = expected[:expected.index(fail) + 1]
        for name in ("order", "finished"):
            actual = (work / name).read_text().splitlines()
            if mode == "coverage":
                self.assertEqual(actual, expected)
            else:
                self.assertEqual(actual[:3], expected[:3])
                self.assertCountEqual(actual[3:], expected[3:])
        for stage in expected:
            command = self.commands[stage]
            if stage != "base-plan":
                command = ["python3", "tools/ci_timing.py", stage, "python3", *command]
            self.assertEqual((work / f"{stage}.argv").read_bytes(), b"\0".join(map(os.fsencode, command)) + b"\0")
        if not fail:
            self.assertEqual((work / "build/ci/base-plan.json").read_text(), "base-plan\n")
            self.assertEqual((work / "build/ci/queue.csv").read_text(), "coverage-queue\n")

    def test_success(self):
        for mode in MODES:
            with self.subTest(mode=mode):
                self.check_mode(mode)

    def test_each_failure(self):
        for mode in MODES:
            for stage in self.commands:
                if mode != "coverage" and stage == "compiler-negatives":
                    continue
                with self.subTest(mode=mode, fail=stage):
                    self.check_mode(mode, stage)

    def test_relative_report_rejected_before_work(self):
        for mode in MODES:
            result = subprocess.run(["bash", SCRIPT, mode, "relative.json"], cwd=self.root,
                                    env=dict(self.env, MODE=mode), capture_output=True, text=True, timeout=5)
            self.assertEqual(result.returncode, 2)
            self.assertIn("absolute", result.stderr)
            self.assertFalse((self.root / "order").exists())


if __name__ == "__main__":
    unittest.main()
