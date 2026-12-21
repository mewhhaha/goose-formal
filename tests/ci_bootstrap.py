"""Exercise the readiness shell and timing wrapper without building or downloading."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]

# Each stub must see the other one start before it can finish. Bound the wait
# so a serialization regression will also terminate the child processes.
KERNEL = r"""
set -euo pipefail
echo private-kernel-output
echo private-kernel-diagnostic >&2
cd "$RUNNER_TEMP"
echo "${GOOXEDO_TIMING:?}" >> kernel.started
until [[ -s bootstrap.started || $SECONDS -ge 4 ]]; do sleep 0.01; done
test -s bootstrap.started
mkdir -p bend/bin bend/bend2
touch bend/bin/bend bendtt
chmod +x bend/bin/bend bendtt
if [[ -v MISSING_KERNEL ]]; then mv bendtt other; fi
printf '%s/bend/bin\n' "$PWD" >> "$GITHUB_PATH"
printf 'BEND_DIR=%s/bend/bend2\nBENDTT=%s/bendtt\n' "$PWD" "$PWD" >> "$GITHUB_ENV"
if [[ -v BAD_PATH ]]; then echo unexpected >> "$GITHUB_PATH"; fi
touch kernel.finished
exit "$KERNEL_STATUS"
"""
COMPILER = r"""
from pathlib import Path
import os
import sys
import time

print("private-bootstrap-output")
print("private-bootstrap-diagnostic", file=sys.stderr)
base = Path(os.environ["RUNNER_TEMP"])
with (base / "bootstrap.started").open("a") as marker:
    print(os.environ["GOOXEDO_TIMING"], file=marker)
with (base / "arguments").open("a") as marker:
    print(sys.argv[1:], file=marker)
assert os.environ["CC"] == "clang-18"
deadline = time.monotonic() + 4
while not (base / "kernel.started").exists():
    if time.monotonic() >= deadline:
        sys.exit(2)
    time.sleep(0.01)
exe = Path("build/bin/goosew")
exe.parent.mkdir(parents=True)
exe.write_text('''#!/bin/bash
test "$1" = --version || exit 5
echo version >> "$RUNNER_TEMP/order"
echo "$VERSION"
exit "$VERSION_STATUS"
''')
exe.chmod(0o700)
(base / "bootstrap.finished").touch()
sys.exit(int(os.environ["BOOTSTRAP_STATUS"]))
"""
SPLIT = r"""
from pathlib import Path
import os
import sys

base = Path(os.environ["RUNNER_TEMP"])
with (base / "order").open("a") as marker:
    print("split", file=marker)
assert (base / "kernel.finished").exists() and (base / "bootstrap.finished").exists()
status = int(os.environ["SPLIT_STATUS"])
if not status:
    target = Path(os.environ["GITHUB_ENV"])
    assert target.resolve() != (base.parent / "env").resolve()
    with target.open("a") as stream:
        print("CI_SPLIT_SHA256=" + "a" * 64, file=stream)
sys.exit(status)
"""


class Bootstrap(unittest.TestCase):
    def check_build(self, status=0, **changes):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            tools = base / "goose-formal/tools"
            compiler = base / "goose-to-wasm"
            runner = base / "runner temp"
            tools.mkdir(parents=True)
            (compiler / "scripts").mkdir(parents=True)
            runner.mkdir()
            for name in ("ci_bootstrap.sh", "ci_timing.py", "ci_readiness.py"):
                shutil.copyfile(ROOT / "tools" / name, tools / name)
            (tools / "ci-bend.sh").write_text(KERNEL)
            (tools / "ci_split.py").write_text(SPLIT)
            (compiler / "scripts/bootstrap.py").write_text(COMPILER)
            (base / "env").write_text("EXISTING=1\n")
            (base / "path").write_text("existing\n")
            env = dict(PATH=os.environ["PATH"], RUNNER_TEMP=str(runner), GOOSEW=str(compiler / "build/bin/goosew"),
                       GITHUB_STEP_SUMMARY=str(base / "summary"), GITHUB_ENV=str(base / "env"),
                       GITHUB_PATH=str(base / "path"), CC="clang-18", KERNEL_STATUS="0", BOOTSTRAP_STATUS="0",
                       VERSION="goose-to-wasm v2026.6-2 (Goose v2026.6)", VERSION_STATUS="0", SPLIT_STATUS="0")
            env.update(changes)
            result = subprocess.run(["python3", "tools/ci_readiness.py"], cwd=tools.parent, env=env,
                                    text=True, capture_output=True, timeout=10)
            self.assertEqual(result.returncode, status, result.stdout + result.stderr)
            summary = (base / "summary").read_text()
            self.assertNotIn("private-", result.stdout + result.stderr + summary)
            report, = [line for line in result.stderr.splitlines() if line.startswith("Readiness bootstrap ")]
            self.assertRegex(report, r"^Readiness bootstrap wall=\d+\.\d{3}s user=\d+\.\d{3}s system=\d+\.\d{3}s "
                                     r"cpu=\d+\.\d{3}s largest_process=\d+KiB sampled_tree_peak=\d+KiB "
                                     r"samples=\d+ max_concurrent_processes=\d+$")
            self.assertEqual(summary.splitlines().count("- " + report), 1)
            self.assertFalse(list(runner.glob("ci-bootstrap.*")))
            mode = env.get("CI_BOOTSTRAP", "serial")
            expected = f"BEND_DIR={runner}/bend/bend2\nBENDTT={runner}/bendtt\n"
            if mode == "split":
                expected += "CI_SPLIT_SHA256=" + "a" * 64 + "\n"
            self.assertEqual((base / "env").read_text(), "EXISTING=1\n" + ("" if status else expected))
            self.assertEqual((base / "path").read_text(), "existing\n" + ("" if status else f"{runner}/bend/bin\n"))
            if mode not in ("serial", "split"):
                self.assertFalse(list(runner.glob("*.started")))
                self.assertFalse((runner / "order").exists())
                self.assertFalse((compiler / "build").exists())
                return

            self.assertLess(summary.index("kernel-build took"), summary.index("bootstrap took"))
            self.assertIn(f"kernel-build={env['KERNEL_STATUS']} bootstrap={env['BOOTSTRAP_STATUS']}", summary)
            kernel, = (runner / "kernel.started").read_text().splitlines()
            bootstrap, = (runner / "bootstrap.started").read_text().splitlines()
            self.assertNotEqual(kernel, bootstrap)
            self.assertTrue(all((runner / f"{stage}.finished").exists() for stage in ("kernel", "bootstrap")))
            args = ["--verify", "--jobs", "3"] if mode == "split" else ["--verify"]
            self.assertEqual((runner / "arguments").read_text().splitlines(), [str(args)])
            order = runner / "order"
            calls = order.read_text().splitlines() if order.exists() else []
            built = env["KERNEL_STATUS"] == env["BOOTSTRAP_STATUS"] == "0"
            verify = ["split"] if mode == "split" and built else []
            if not built or (verify and env["SPLIT_STATUS"] != "0"):
                self.assertEqual(calls, verify)
                self.assertNotIn(env["GOOSEW"], result.stdout)
            elif "BAD_PATH" not in env and "MISSING_KERNEL" not in env:
                self.assertEqual(calls, [*verify, "version"])
            if not status:
                for tool in (env["GOOSEW"], runner / "bendtt", runner / "bend/bin/bend"):
                    self.assertIn(f"  {tool}\n", result.stdout)

    def test_success(self):
        self.check_build()
        self.check_build(CI_BOOTSTRAP="serial")
        self.check_build(CI_BOOTSTRAP="split")

    def test_invalid_mode_before_builds(self):
        for mode in ("", "unknown", "Split", "split "):
            with self.subTest(mode=mode):
                self.check_build(2, CI_BOOTSTRAP=mode)

    def test_split_failures_never_retry_or_publish(self):
        self.check_build(19, CI_BOOTSTRAP="split", BOOTSTRAP_STATUS="19")
        self.check_build(17, CI_BOOTSTRAP="split", KERNEL_STATUS="17")
        self.check_build(29, CI_BOOTSTRAP="split", SPLIT_STATUS="29")
        self.check_build(1, CI_BOOTSTRAP="split", VERSION="wrong")

    def test_both_statuses_required(self):
        self.check_build(17, KERNEL_STATUS="17")
        self.check_build(19, BOOTSTRAP_STATUS="19")
        self.check_build(17, KERNEL_STATUS="17", BOOTSTRAP_STATUS="19")

    def test_pin_checks(self):
        self.check_build(1, VERSION="wrong")
        self.check_build(23, VERSION_STATUS="23")
        self.check_build(1, BAD_PATH="1")
        self.check_build(1, MISSING_KERNEL="1")


if __name__ == "__main__":
    unittest.main()
