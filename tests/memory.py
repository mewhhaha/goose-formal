"""Check how proofs share the memory of a machine."""

import os
from pathlib import Path
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import memory


class Shares(unittest.TestCase):
    def setUp(self):
        self.ends = []
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        for patch in (mock.patch.object(memory, "FOLDER", Path(temp.name)),
                      mock.patch.object(memory, "budget", lambda: 10),
                      mock.patch.object(memory, "USUAL", 2),
                      mock.patch.object(memory, "LARGE", {"large": 7, "huge": 99}),
                      mock.patch.object(memory.time, "sleep", lambda seconds, sleep=time.sleep: sleep(0.01)),
                      mock.patch.dict(os.environ, GOOXEDO_JOBS="4")):
            patch.start()
            self.addCleanup(patch.stop)

    def start(self, name="usual", alone=False):
        """Run a proof on another thread. Return its start, and an event that ends it."""
        started, end = threading.Event(), threading.Event()

        def proof():
            with memory.share(name, alone):
                started.set()
                end.wait(10)

        thread = threading.Thread(target=proof)
        thread.start()
        self.ends.append(end)
        self.addCleanup(thread.join)
        self.addCleanup(lambda: [end.set() for end in self.ends])
        return started, end

    def test_four_usual_proofs_run_together(self):
        for _ in range(4):
            self.assertTrue(self.start()[0].wait(5))

    def test_two_large_proofs_follow_each_other(self):
        first, end = self.start("large")
        self.assertTrue(first.wait(5))
        self.assertTrue(self.start()[0].wait(5))
        second, _ = self.start("large")
        self.assertFalse(second.wait(0.2))
        end.set()
        self.assertTrue(second.wait(5))

    def test_a_large_proof_is_not_overtaken(self):
        ends = [self.start() for _ in range(4)]
        for started, _ in ends:
            self.assertTrue(started.wait(5))
        large, end_large = self.start("large")
        self.assertFalse(large.wait(0.2))
        late, _ = self.start()
        ends[0][1].set()
        ends[1][1].set()
        self.assertFalse(late.wait(0.2))
        ends[2][1].set()
        self.assertTrue(large.wait(5))

    def test_one_that_needs_everything_runs_alone(self):
        for name, alone in (("huge", False), ("usual", True)):
            first, end = self.start()
            self.assertTrue(first.wait(5))
            single, end_single = self.start(name, alone)
            self.assertFalse(single.wait(0.2))
            end.set()
            self.assertTrue(single.wait(5))
            last, end_last = self.start()
            self.assertFalse(last.wait(0.2))
            end_single.set()
            self.assertTrue(last.wait(5))
            end_last.set()

    def test_a_single_job_never_waits(self):
        with mock.patch.dict(os.environ, GOOXEDO_JOBS="1"), memory.share("huge"), memory.share("huge"):
            pass

    def test_a_command_keeps_its_output_and_code(self):
        code = "import sys; x = bytearray(80_000_000); print('out'); print('err', file=sys.stderr); sys.exit(3)"
        result, peak = memory.run([sys.executable, "-c", code], cwd=ROOT, env=dict(os.environ))
        self.assertEqual((result.returncode, result.stdout, result.stderr), (3, b"out\n", b"err\n"))
        self.assertGreater(peak, 78_000)
        self.assertEqual(memory.run([sys.executable, "-c", "import os; os.abort()"], cwd=ROOT, env=dict(os.environ))[0].returncode, -6)


if __name__ == "__main__":
    unittest.main()
