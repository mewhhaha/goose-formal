"""Check when a proof may start beside others."""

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


class Turns(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.left = 100 * memory.NEEDED
        for patch in (mock.patch.object(memory, "FOLDER", Path(temp.name)),
                      mock.patch.object(memory, "available", lambda: self.left),
                      mock.patch.object(memory.time, "sleep", lambda seconds, sleep=time.sleep: sleep(0.01)),
                      mock.patch.dict(os.environ, GOOXEDO_JOBS="4")):
            patch.start()
            self.addCleanup(patch.stop)

    def start(self, alone=False):
        """Run a proof on another thread. Return its start, and an event that ends it."""
        started, end = threading.Event(), threading.Event()

        def proof():
            with memory.turn(alone):
                started.set()
                end.wait(10)

        thread = threading.Thread(target=proof)
        thread.start()
        self.addCleanup(thread.join)
        self.addCleanup(end.set)
        return started, end

    def test_proofs_run_together_while_there_is_memory(self):
        for _ in range(4):
            self.assertTrue(self.start()[0].wait(5))

    def test_a_proof_waits_for_memory_but_the_only_one_starts(self):
        self.left = 0
        first, end = self.start()
        self.assertTrue(first.wait(5))
        second, _ = self.start()
        self.assertFalse(second.wait(0.2))
        end.set()
        self.assertTrue(second.wait(5))

    def test_the_last_proof_shows_its_size_first(self):
        self.left = memory.NEEDED
        with mock.patch.object(memory, "SETTLED", 0.5):
            self.assertTrue(self.start()[0].wait(5))
            second, _ = self.start()
            self.assertFalse(second.wait(0.2))
            self.assertTrue(second.wait(5))

    def test_nothing_runs_beside_a_proof_that_wants_to_be_alone(self):
        first, end = self.start()
        self.assertTrue(first.wait(5))
        alone, end_alone = self.start(alone=True)
        self.assertFalse(alone.wait(0.2))
        end.set()
        self.assertTrue(alone.wait(5))
        last, _ = self.start()
        self.assertFalse(last.wait(0.2))
        end_alone.set()
        self.assertTrue(last.wait(5))

    def test_a_single_job_never_waits(self):
        self.left = 0
        with mock.patch.dict(os.environ, GOOXEDO_JOBS="1"), memory.turn(), memory.turn(alone=True):
            pass


if __name__ == "__main__":
    unittest.main()
