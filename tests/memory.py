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
from tools import ci_timing, memory


class ProofMemory(unittest.TestCase):
    def test_only_the_proofs_own_tree_counts(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = Path(tmp)
            for pid, parent, rss in [(1, 0, 100), (2, 1, 200), (3, 1, 300), (4, 2, 400), (5, 1, 500)]:
                folder = proc / str(pid)
                folder.mkdir()
                (folder / "status").write_text(f"PPid: {parent}\nVmRSS:  {rss} kB\n")
            (proc / "6").mkdir()  # Exited mid-sample.
            task = proc / "children"
            task.write_text("2 5")
            # Another thread owns 3 and 5 predates the proof.
            self.assertEqual(ci_timing.proof_rss(proc, 1, task, {5}), 600)
            task.unlink()
            self.assertEqual(ci_timing.proof_rss(proc, 1, task, {5}), 0)
            with mock.patch.object(threading, "active_count", return_value=2):
                self.assertEqual(ci_timing.proof_rss(proc, 1, None, {5}), 0)
                self.assertEqual(ci_timing.proof_rss(proc, 1, None, {3, 5}), 600)

    @unittest.skipUnless(sys.platform == "linux", "Linux process accounting")
    def test_flags_only_samples_above_the_estimate(self):
        sampled = threading.Event()

        def sample(*args):
            sampled.set()
            return 3_000_001

        with tempfile.NamedTemporaryFile() as log, mock.patch.dict(os.environ, GOOXEDO_TIMING=log.name), \
                mock.patch.object(ci_timing, "proof_rss", sample), mock.patch.object(ci_timing, "note") as note, \
                mock.patch.object(memory, "USUAL", 3), mock.patch.object(memory, "LARGE", {"known": 4}):
            for name in ("unknown", "known"):
                sampled.clear()
                with ci_timing.phase("bend", case=f"proof:{name}"):
                    self.assertTrue(sampled.wait(5))
            self.assertEqual(note.call_args_list, [
                mock.call("tree-kb proof:unknown 3000001"),
                mock.call("over-share-kb proof:unknown 3000001 estimate 3000000"),
                mock.call("tree-kb proof:known 3000001"),
            ])

    def test_no_sampling_when_timing_is_disabled(self):
        with mock.patch.dict(os.environ, GOOXEDO_TIMING=""), mock.patch.object(ci_timing, "observe_proof") as observe:
            with ci_timing.phase("bend", case="proof:unknown"):
                pass
            observe.assert_not_called()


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
