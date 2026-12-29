"""Exercise the actual store mutation, worker pool and cleanup without a proof build."""
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import pair_writes

ASSERTION = "AssertionError [ERR_ASSERTION]: cell 7 set to "


class LiveTimeout(unittest.TestCase):
    def setUp(self):
        self.folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        # Bypass only the separate checked-IR test. Fourteen stores give
        # three changes each, enough to reach the Wasm checks.
        stores = [{"id": i, "kind": 36, "token": i, "left": -1} for i in range(14)]
        ir = {"nodes": {-1: {"kind": 0}, **{n["id"]: n for n in stores}},
              "tokens": [{} for _ in stores]}
        body = SimpleNamespace(records=[{"fields": []}],
                               evidence={"functions": [0, 1, 2], "nodes": stores})
        self.enterContext(patch.object(pair_writes, "checked_rows", return_value=(ir, 0, body)))
        self.enterContext(patch.object(pair_writes, "reject_ir"))

    def exercise(self, level, jobs, run):
        # Only the store scanner sees these bytes. Exclude six growth triples.
        triple = b"\x37\x03\x00....\x36\x02\x00....\x36\x02\x04"
        prefix = triple * 6
        data = prefix + b"\x3a\x00\x00" * 32
        offsets = range(len(prefix), len(data), 3)
        target = dict(optimization=level, instruction_offset=0, end_offset=len(data), callees=[])
        if level == 0:
            target["end_offset"] = offsets[24]
            for i, name in enumerate(("life_mark_dirty_gcell", "life_mark_dirty_groot")):
                start = offsets[24 + 4 * i]
                target["callees"].append(dict(name=name, instruction_offset=start, end_offset=start + 12))
        receipt = json.dumps({"wasm": target}).encode()
        (self.folder / "receipt.json").write_bytes(receipt)
        (self.folder / "Module.wasm").write_bytes(data)
        cases = {}

        def child(cmd, *, capture_output, text, timeout):
            node, script, case = cmd
            self.assertEqual((node, script), ("node", pair_writes.ROOT / "tests/wasm.mjs"))
            self.assertEqual((capture_output, text, timeout), (True, True, 90))
            self.assertNotEqual(case, self.folder)
            self.assertEqual((case / "receipt.json").read_bytes(), receipt)
            altered = (case / "Module.wasm").read_bytes()
            at = altered.index(b"\x1a\x1a\x01")
            self.assertEqual(altered, data[:at] + b"\x1a\x1a\x01" + data[at + 3:])
            cases[at] = case
            return run(cmd, offsets.index(at), at, timeout)

        try:
            with patch.dict(os.environ, GOOXEDO_JOBS=str(jobs)), patch.object(subprocess, "run", child):
                pair_writes.check_live(self.folder)
        finally:
            for case in cases.values():
                self.assertFalse(case.exists(), case)
            self.assertEqual((self.folder / "receipt.json").read_bytes(), receipt)
            self.assertEqual((self.folder / "Module.wasm").read_bytes(), data)
        return cases

    def test_timeout_wins_over_partial_mismatch(self):
        # A late helper failure at -O0 and a mid-batch root failure at -O2.
        for level, jobs, fail, offset in ((0, 1, 31, 195), (2, 4, 11, 135)):
            with self.subTest(level=level, jobs=jobs):
                expired = []

                def expire(cmd, index, at, timeout):
                    if index == fail:
                        error = subprocess.TimeoutExpired(cmd, timeout, stderr=(ASSERTION + "1").encode())
                        expired.append(error)
                        raise error
                    return subprocess.CompletedProcess(cmd, 1, "", ASSERTION + "1")

                with self.assertRaises(AssertionError) as caught:
                    self.exercise(level, jobs, expire)
                self.assertEqual(len(expired), 1)
                self.assertEqual(str(caught.exception),
                                 f"life_set_live store omission at byte {offset} timed out after 90s")
                self.assertIs(caught.exception.__cause__, expired[0])

    @unittest.skipUnless(os.name == "posix", "check POSIX kill status")
    def test_real_child_is_killed_and_reaped(self):
        real_run, popen = subprocess.run, subprocess.Popen
        children = []

        def start(*args, **kwargs):
            proc = popen(*args, **kwargs)
            children.append(proc)
            return proc

        def stall(cmd, index, at, timeout):
            # Keep even a broken timeout finite. Only shorten the real wait.
            if index:
                return subprocess.CompletedProcess(cmd, 1, "", ASSERTION + "1")
            return real_run(["node", "-e", "setTimeout(() => {}, 4000)"],
                            capture_output=True, text=True, timeout=0.2)

        with patch.object(subprocess, "Popen", start), self.assertRaises(AssertionError) as caught:
            self.exercise(2, 1, stall)
        self.assertEqual(str(caught.exception), "life_set_live store omission at byte 102 timed out after 0.2s")
        self.assertIsInstance(caught.exception.__cause__, subprocess.TimeoutExpired)
        self.assertEqual(len(children), 1)
        self.assertEqual(children[0].returncode, -signal.SIGKILL)
        with self.assertRaises(ChildProcessError):
            os.waitpid(children[0].pid, os.WNOHANG)

    def test_only_a_nonzero_mismatch_counts(self):
        for code, error in ((0, ASSERTION + "1"), (1, "unrelated error"),
                            (-9, ASSERTION + "1"), (1, ASSERTION + "10"),
                            (1, "unrelated error: cell 7 set to 1")):
            with self.subTest(code=code, error=error), self.assertRaisesRegex(
                    AssertionError, "invalid store omission at 102"):
                self.exercise(2, 1, lambda cmd, *_: subprocess.CompletedProcess(cmd, code, "", error))

    def test_six_expected_summaries_still_pass(self):
        def mismatch(cmd, index, at, timeout):
            fields = ("live_words", "live_holder_words", "local_holder_words")
            error = ASSERTION + str(index % 2)
            if index < 6:
                error += f", stale {fields[index // 2]}"
            return subprocess.CompletedProcess(cmd, 1, "", error)

        # Do not log synthetic results as evidence of actual Wasm execution.
        with patch.object(pair_writes, "print", create=True):
            self.assertEqual(len(self.exercise(2, 4, mismatch)), 32)


if __name__ == "__main__":
    unittest.main()
