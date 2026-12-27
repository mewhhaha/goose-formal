"""Exercise the readiness shell and timing wrapper without building or downloading."""

from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]

# Neither stub may finish until the other starts. Opening the FIFO for writing
# blocks until the kernel stub opens it. The timeouts bound a serialization bug.
KERNEL = r"""
set -euo pipefail
echo private-kernel-output
echo private-kernel-diagnostic >&2
cd "$RUNNER_TEMP"
echo "${GOOXEDO_TIMING:?}" > kernel.started
read -r -t 25 peer <> bootstrap.ready
test "$peer" = started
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
import signal
import sys

print("private-bootstrap-output")
print("private-bootstrap-diagnostic", file=sys.stderr)
assert sys.argv[1:] == ["--verify"] and os.environ["CC"] == "clang-18"
base = Path(os.environ["RUNNER_TEMP"])
(base / "bootstrap.started").write_text(os.environ["GOOXEDO_TIMING"])
signal.alarm(25)
(base / "bootstrap.ready").write_text("started\n")
signal.alarm(0)
assert (base / "kernel.started").stat().st_size
exe = Path("build/bin/goosew")
exe.parent.mkdir(parents=True)
exe.write_text('#!/bin/bash\ntest "$1" = --version || exit 5\necho "$VERSION"\nexit "$VERSION_STATUS"\n')
exe.chmod(0o700)
(base / "bootstrap.finished").touch()
sys.exit(int(os.environ["BOOTSTRAP_STATUS"]))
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
            os.mkfifo(runner / "bootstrap.ready")
            for name in ("ci_bootstrap.sh", "ci_timing.py"):
                shutil.copyfile(ROOT / "tools" / name, tools / name)
            (tools / "ci-bend.sh").write_text(KERNEL)
            (compiler / "scripts/bootstrap.py").write_text(COMPILER)
            (base / "env").write_text("EXISTING=1\n")
            (base / "path").write_text("existing\n")
            env = dict(PATH=os.environ["PATH"], RUNNER_TEMP=str(runner), GOOSEW=str(compiler / "build/bin/goosew"),
                       GITHUB_STEP_SUMMARY=str(base / "summary"), GITHUB_ENV=str(base / "env"),
                       GITHUB_PATH=str(base / "path"), CC="clang-18", KERNEL_STATUS="0", BOOTSTRAP_STATUS="0",
                       VERSION="goose-to-wasm v2026.6-2 (Goose v2026.6)", VERSION_STATUS="0")
            env.update(changes)
            result = subprocess.run(["bash", "tools/ci_bootstrap.sh"], cwd=tools.parent, env=env,
                                    text=True, capture_output=True, timeout=40)
            self.assertEqual(result.returncode, status, result.stdout + result.stderr)
            summary = (base / "summary").read_text()
            self.assertNotIn("private-", result.stdout + result.stderr + summary)
            self.assertLess(summary.index("kernel-build took"), summary.index("bootstrap took"))
            self.assertIn(f"kernel-build={env['KERNEL_STATUS']} bootstrap={env['BOOTSTRAP_STATUS']}", summary)
            self.assertNotEqual((runner / "kernel.started").read_text().strip(),
                                (runner / "bootstrap.started").read_text().strip())
            self.assertTrue(all((runner / f"{stage}.finished").exists() for stage in ("kernel", "bootstrap")))
            self.assertFalse(list(runner.glob("ci-bootstrap.*")))
            expected = f"BEND_DIR={runner}/bend/bend2\nBENDTT={runner}/bendtt\n"
            self.assertEqual((base / "env").read_text(), "EXISTING=1\n" + ("" if status else expected))
            self.assertEqual((base / "path").read_text(), "existing\n" + ("" if status else f"{runner}/bend/bin\n"))
            if not status:
                for tool in (env["GOOSEW"], runner / "bendtt", runner / "bend/bin/bend"):
                    self.assertIn(f"  {tool}\n", result.stdout)

    def check_cached(self, status=0, *, kernel=b"kernel", version="goose-to-wasm v2026.6-2 (Goose v2026.6)"):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            tools, runner = base / "goose-formal/tools", base / "runner temp"
            tools.mkdir(parents=True)
            shutil.copyfile(ROOT / "tools/ci_bootstrap.sh", tools / "ci_bootstrap.sh")
            pin = sha256(b"kernel").hexdigest()
            (tools / "ci-bend.sh").write_text(f'exit 9\necho "{pin}  $BENDTT" | sha256sum -c -\n')
            goosew = base / "goosew"
            goosew.write_text(f"#!/bin/bash\necho '{version}'\n")
            bend = runner / "bend/bin/bend"
            bend.parent.mkdir(parents=True)
            bend.touch()
            (runner / "bendtt").write_bytes(kernel)
            for tool in (goosew, bend, runner / "bendtt"):
                tool.chmod(0o700)
            env = dict(PATH=os.environ["PATH"], RUNNER_TEMP=str(runner), GOOSEW=str(goosew), CI_TOOLS_CACHED="true",
                       GITHUB_STEP_SUMMARY=str(base / "summary"), GITHUB_ENV=str(base / "env"),
                       GITHUB_PATH=str(base / "path"))
            result = subprocess.run(["bash", "tools/ci_bootstrap.sh"], cwd=tools.parent, env=env,
                                    text=True, capture_output=True, timeout=10)
            self.assertEqual(result.returncode, status, result.stdout + result.stderr)
            self.assertEqual((base / "env").exists(), not status)
            if not status:
                self.assertEqual((base / "env").read_text(), f"BEND_DIR={runner}/bend/bend2\nBENDTT={runner}/bendtt\n")
                self.assertEqual((base / "path").read_text(), f"{runner}/bend/bin\n")

    def test_cached_builds_keep_pin_checks(self):
        self.check_cached()
        self.check_cached(1, kernel=b"changed")
        self.check_cached(1, version="wrong")

    def test_real_kernel_pin_is_found(self):
        # The cached path reads the pin that the build itself must match.
        script = (ROOT / "tools/ci-bend.sh").read_text()
        self.assertEqual(len(re.findall(r'^echo "[0-9a-f]{64}  \$BENDTT"', script, re.M)), 1)

    def test_success(self):
        self.check_build()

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
