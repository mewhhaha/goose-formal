"""Check that a helper follows the batch's status file from round to round."""

import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.follow_gate import checkout, follow, parse, reserve

ONE, TWO, BASE = "1" * 40, "2" * 40, "b" * 40


def text(commit):
    return (f"# Status\n\n      git fetch /files/batch.bundle batch4\n"
            f"      python3 tools/local_gate.py --commit {commit} --base {BASE} --join\n\nNotes\n")


class Status(unittest.TestCase):
    def test_reads_both_commands(self):
        self.assertEqual(parse(text(ONE)), ("/files/batch.bundle", "batch4", ONE, BASE))

    def test_missing_cut_or_repeated_commands_are_no_round(self):
        for wrong in ("", text(ONE)[:-60], text(ONE[:12]), text(ONE) + text(TWO), text(f"{ONE}; true")):
            self.assertIsNone(parse(wrong), wrong)


class Rounds(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.status = Path(folder.name) / "STATUS.md"
        self.status.write_text(text(ONE))
        self.runs = []

    def launch(self, command):
        def start(target):
            self.runs.append((target[2], subprocess.Popen(command)))
            return self.runs[-1][1]
        return start

    def follow(self, prepare, command, **options):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            follow(self.status, prepare, self.launch(command), poll=0.02, **options)
        return out.getvalue()

    def test_a_new_commit_replaces_the_running_round(self):
        def move():
            while not self.runs:
                time.sleep(0.01)
            self.status.write_text("half written")
            time.sleep(0.1)
            self.assertIsNone(self.runs[0][1].poll())
            self.status.write_text(text(TWO))
            while len(self.runs) < 2:
                time.sleep(0.01)
            self.runs[1][1].kill()
        mover = threading.Thread(target=move)
        mover.start()
        self.follow(lambda target: None, ["sleep", "60"], idle=0.3)
        mover.join()
        self.assertEqual([commit for commit, _ in self.runs], [ONE, TWO])
        self.assertTrue(all(run.poll() is not None for _, run in self.runs))

    def test_a_finished_round_runs_once(self):
        self.follow(lambda target: None, ["true"], idle=0.3)
        self.assertEqual(len(self.runs), 1)

    def test_a_late_bundle_is_fetched_again(self):
        tries = []

        def prepare(target):
            tries.append(target)
            if len(tries) < 3:
                raise subprocess.CalledProcessError(1, "git fetch")
        self.follow(prepare, ["true"], idle=0.3)
        self.assertEqual((len(tries), len(self.runs)), (3, 1))

    def test_waits_for_another_gate_and_keeps_fetch_head(self):
        folder = self.status.parent
        git = lambda *args, at="user": subprocess.run(["git", "-C", folder / at, "-c", "user.name=t", "-c", "user.email=t@t", *args],
                                                      check=True, capture_output=True, text=True).stdout.strip()
        subprocess.run(["git", "init", "-q", "-b", "main", folder / "origin"], check=True)
        git("commit", "-q", "--allow-empty", "-m", "base", at="origin")
        subprocess.run(["git", "clone", "-q", folder / "origin", folder / "user"], check=True)
        base = git("rev-parse", "HEAD")
        git("checkout", "-q", "-b", "batch4", at="origin")
        git("commit", "-q", "--allow-empty", "-m", "round", at="origin")
        git("bundle", "create", folder / "batch.bundle", "main..batch4", at="origin")
        head = git("rev-parse", "HEAD", at="origin")
        target = folder / "batch.bundle", "batch4", head, base
        with reserve(folder / "lock"), self.assertRaises(OSError):
            checkout(folder / "user", target, folder / "round", folder / "lock")
        checkout(folder / "user", target, folder / "round", folder / "lock")
        self.assertEqual(git("rev-parse", "HEAD", at="round"), head)
        self.assertFalse((folder / "user/.git/FETCH_HEAD").exists())

    def test_leaving_ends_the_round(self):
        def prepare(target):
            if target[2] == TWO:
                raise KeyboardInterrupt
        threading.Timer(0.2, lambda: self.status.write_text(text(TWO))).start()
        with self.assertRaises(KeyboardInterrupt):
            self.follow(prepare, ["sleep", "60"])
        self.assertIsNotNone(self.runs[0][1].poll())


if __name__ == "__main__":
    unittest.main()
