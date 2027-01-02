"""Check how proofs share the memory of a machine."""

import fcntl
import os
from pathlib import Path
import runpy
import subprocess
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
            for stage in ("bend", "bendtt"):
                for name in ("unknown", "known"):
                    sampled.clear()
                    with ci_timing.phase(stage, case=f"proof:{name}"):
                        self.assertTrue(sampled.wait(5))
            self.assertEqual(note.call_args_list, [
                mock.call("tree-kb proof:unknown 3000001"),
                mock.call("over-share-kb proof:unknown 3000001 estimate 3000000"),
                mock.call("tree-kb proof:known 3000001"),
                mock.call("tree-kb bendtt:unknown 3000001"),
                mock.call("over-share-kb bendtt:unknown 3000001 estimate 3000000"),
                mock.call("tree-kb bendtt:known 3000001"),
            ])

    def test_no_sampling_when_timing_is_disabled(self):
        with mock.patch.dict(os.environ, GOOXEDO_TIMING=""), mock.patch.object(ci_timing, "observe_proof") as observe:
            for stage in ("bend", "bendtt"):
                with ci_timing.phase(stage, case="proof:unknown"):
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

    def test_exclusive_retry_drains_slots_outside_new_budget(self):
        first, release = self.start()
        self.assertTrue(first.wait(5))
        second, finish = self.start()
        self.assertTrue(second.wait(5))
        release.set()
        with mock.patch.object(memory, "budget", lambda: 2):
            retry, _ = self.start(alone=True)
            self.assertFalse(retry.wait(0.2))
            finish.set()
            self.assertTrue(retry.wait(5))

    def test_a_single_job_never_waits(self):
        with mock.patch.dict(os.environ, GOOXEDO_JOBS="1"), memory.share("huge"), memory.share("huge"):
            pass

    def test_a_command_keeps_its_output_and_code(self):
        code = "import sys; x = bytearray(80_000_000); print('out'); print('err', file=sys.stderr); sys.exit(3)"
        result, peak = memory.run([sys.executable, "-c", code], cwd=ROOT, env=dict(os.environ))
        self.assertEqual((result.returncode, result.stdout, result.stderr), (3, b"out\n", b"err\n"))
        self.assertGreater(peak, 78_000)
        self.assertEqual(memory.run([sys.executable, "-c", "import os; os.abort()"], cwd=ROOT, env=dict(os.environ))[0].returncode, -6)


class Capacity(unittest.TestCase):
    def setUp(self):
        temp = self.enterContext(tempfile.TemporaryDirectory())
        self.mount = Path(temp)
        self.group = self.mount / "pool" / "job"
        self.group.mkdir(parents=True)
        self.proc = {
            "/proc/meminfo": "MemTotal: 16000000 kB\nMemAvailable: 15500000 kB\n",
            "/proc/self/cgroup": "0::/pool/job\n",
            "/proc/self/mountinfo": f"1 2 0:7 / {self.mount} rw - cgroup2 cgroup rw\n",
        }
        read = Path.read_text

        def fixture(path, *args, **kwargs):
            if str(path) in self.proc:
                return self.proc[str(path)]
            return read(path, *args, **kwargs)

        self.enterContext(mock.patch.object(Path, "read_text", fixture))

    def test_v2_respects_parent_limit_and_other_usage(self):
        (self.group / "memory.max").write_text("max")
        (self.group.parent / "memory.max").write_text(str(8 * memory.UNIT))
        used = self.group.parent / "memory.current"
        used.write_text(str(memory.UNIT))
        self.assertEqual(memory.budget(), 5)
        used.write_text(str(7 * memory.UNIT))
        self.assertEqual(memory.budget(), 1)

    def test_v1_subtree_mount(self):
        self.proc["/proc/self/cgroup"] = "3:memory:/ci/pool/job\n0::/\n"
        self.proc["/proc/self/mountinfo"] = f"1 2 0:7 /ci {self.mount} rw - cgroup cgroup rw,memory\n"
        (self.group / "memory.limit_in_bytes").write_text(str(9 * memory.UNIT))
        (self.group / "memory.usage_in_bytes").write_text("0")
        self.assertEqual(memory.budget(), 6)

    def test_floor_and_live_headroom(self):
        self.proc["/proc/meminfo"] = "MemTotal: 15600000 kB\nMemAvailable: 15000000 kB\n"
        self.assertEqual(memory.budget(), 12)
        self.proc["/proc/meminfo"] = "MemTotal: 15600000 kB\nMemAvailable: 5000000 kB\n"
        self.assertEqual(memory.budget(), 4)

    def test_unknown_capacity_serializes(self):
        self.proc["/proc/self/mountinfo"] = ""
        self.assertEqual(memory.budget(), 1)
        self.proc["/proc/meminfo"] = ""
        self.assertEqual(memory.budget(), 1)


class Attempts(unittest.TestCase):
    def setUp(self):
        self.folder = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.proof = self.folder / "Proof.bendtt"
        self.enterContext(mock.patch.dict(os.environ, GOOXEDO_JOBS="4", CI_FAST=""))
        self.enterContext(mock.patch.object(memory, "FOLDER", self.folder / "locks"))
        self.enterContext(mock.patch.object(memory, "budget", return_value=13))
        self.modes = []

    def exclusive(self):
        # Open an independent descriptor as a competing ordinary job would.
        with (memory.FOLDER / "active").open("a") as active:
            try:
                fcntl.flock(active, fcntl.LOCK_SH | fcntl.LOCK_NB)
            except BlockingIOError:
                return True
            return False

    def elaborate(self, codes, *, later=False, kernel_codes=(0,), label="small"):
        cli = runpy.run_path(str(ROOT / "gooxedo"))
        if later:
            with (self.folder / "PROOF.bend").open("wb") as script:
                script.truncate(cli["LARGE_PROOF"] + 1)
        self.calls = []
        self.checks = []

        def run(command, *, cwd, env, pass_fds):
            only = bool(env.get("CI_FAST_ONLY"))
            self.modes.append((bool(env.get("CI_FAST")), only))
            self.assertEqual(bool(pass_fds), not only)
            output = Path(env["GOOXEDO_PROOF"])
            self.assertFalse(output.exists())
            self.calls.append((not only and self.exclusive(), output))
            code = codes[len(self.calls) - 1]
            output.write_text("partial" if code else "complete")
            stdout = b"" if code else cli["VERDICT"].encode()
            return subprocess.CompletedProcess(command, code, stdout, b""), 1

        def check(command, *, pass_fds, **kwargs):
            self.assertTrue(pass_fds)
            self.assertFalse(self.proof.exists())
            self.assertEqual(command[1], self.calls[-1][1])
            self.assertEqual(command[1].read_text(), "complete")
            self.checks.append(self.exclusive())
            code = kernel_codes[len(self.checks) - 1]
            return subprocess.CompletedProcess(command, code, "" if code else cli["VERDICT"])

        with mock.patch.object(memory, "run", run), mock.patch.object(subprocess, "run", check):
            cli["elaborate"](self.folder, "bend", Path(sys.executable), self.proof, False, None, None, label)

    def test_retry_stays_exclusive_through_delayed_kernel(self):
        self.elaborate([134, 0], later=True)
        self.assertEqual([alone for alone, path in self.calls], [False, True])
        self.assertNotEqual(self.calls[0][1], self.calls[1][1])
        self.assertEqual(self.checks, [True])
        self.assertEqual(self.proof.read_text(), "complete")

    def test_delayed_kernel_reports_one_case_per_attempt(self):
        log = self.folder / "timing"
        with mock.patch.dict(os.environ, GOOXEDO_TIMING=str(log)), \
                mock.patch.object(os, "write", wraps=os.write) as write:
            self.elaborate([0, 0], later=True, kernel_codes=(-9, 0))
        times = [line.split()[1] for line in log.read_text().splitlines() if line.startswith("bendtt ")]
        self.assertEqual(len(times), 2)
        cases = [data for (fd, data), _ in write.call_args_list if fd == 2 and data.startswith(b"case-ns bendtt ")]
        self.assertEqual(cases, [f"case-ns bendtt proof:small {ns}\n".encode() for ns in times])
        self.assertEqual(self.checks, [False, True])
        self.assertEqual(self.proof.read_text(), "complete")

    def test_fast_servers_get_one_attempt_without_a_share(self):
        with mock.patch.dict(os.environ, CI_FAST="servers"):
            self.elaborate([0])
            self.assertEqual(self.modes, [(True, True)])
            self.proof.unlink()
            self.modes.clear()
            # They don't settle this one, so the official tools run as usual.
            self.elaborate([75, 134, 0])
        self.assertEqual(self.modes, [(True, True), (False, False), (False, False)])
        self.assertEqual([alone for alone, path in self.calls], [False, False, True])
        self.assertEqual(self.proof.read_text(), "complete")

    def test_short_scripts_keep_the_fast_path_and_official_fallback(self):
        with mock.patch.dict(os.environ, CI_FAST="servers"):
            self.elaborate([0], label="cg_emit_in_span (root 1)")
            self.assertEqual(self.modes, [(True, True)])
            self.assertEqual(self.checks, [])
            self.proof.unlink()
            self.modes.clear()
            self.elaborate([75, 0], label="node_extra_index (root 2)")
            self.assertEqual(self.modes, [(True, True), (False, False)])
            self.assertEqual(self.checks, [])

    def test_killed_kernel_gets_one_fresh_exclusive_attempt(self):
        self.elaborate([0, 0], later=True, kernel_codes=(-9, 0))
        self.assertEqual(self.checks, [False, True])
        self.assertNotEqual(self.calls[0][1], self.calls[1][1])
        self.assertEqual(self.proof.read_text(), "complete")

    def test_bend_and_kernel_share_one_retry(self):
        with self.assertRaisesRegex(ValueError, "BendTT crashed"):
            self.elaborate([134, 0], later=True, kernel_codes=(137,))
        self.assertEqual(self.checks, [True])
        self.assertFalse(self.proof.exists())

    def test_kernel_refusal_never_publishes_or_retries(self):
        with self.assertRaisesRegex(ValueError, "BendTT rejected"):
            self.elaborate([0], later=True, kernel_codes=(1,))
        self.assertEqual(self.checks, [False])
        self.assertFalse(self.proof.exists())

    def test_saved_book_is_rechecked_unchanged_after_abort(self):
        cli = runpy.run_path(str(ROOT / "gooxedo"))
        self.proof.write_bytes(b"saved")
        checks = []

        def check(command, *, pass_fds, **kwargs):
            self.assertTrue(pass_fds)
            self.assertEqual(command[1].read_bytes(), b"saved")
            checks.append(self.exclusive())
            if len(checks) == 1:
                return subprocess.CompletedProcess(command, -6, "")
            return subprocess.CompletedProcess(command, 0, cli["VERDICT"])

        with mock.patch.dict(os.environ, BENDTT=sys.executable), mock.patch.object(subprocess, "run", check):
            cli["check_saved"](self.folder, "small")
        self.assertEqual(checks, [False, True])

    def test_two_crashes_leave_no_partial_book(self):
        with self.assertRaisesRegex(ValueError, "exit 137"):
            self.elaborate([-9, 137])
        self.assertFalse(self.proof.exists())
        self.assertTrue(all(not path.exists() for alone, path in self.calls))

    def test_refusal_is_final(self):
        with self.assertRaisesRegex(ValueError, "exit 1"):
            self.elaborate([1])
        self.assertEqual(len(self.calls), 1)

    def test_direct_child_keeps_reservation_after_owner_dies(self):
        # The launcher exits without running Python cleanup. Its child blocks
        # on stdin until the test closes the pipe. No polling of job timing.
        launcher = """
import os, subprocess, sys
from pathlib import Path
from tools import memory
memory.FOLDER = Path(sys.argv[1])
memory.budget = lambda: 13
with memory.share("small", True) as locks:
    subprocess.Popen([sys.executable, "-c", "import sys; sys.stdin.read()"], pass_fds=locks)
    os._exit(0)
"""
        with subprocess.Popen([sys.executable, "-c", launcher, str(memory.FOLDER)], cwd=ROOT,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as parent:
            self.assertEqual(parent.wait(timeout=5), 0)
            try:
                self.assertTrue(self.exclusive())
            finally:
                parent.communicate(timeout=5)
        self.assertFalse(self.exclusive())


if __name__ == "__main__":
    unittest.main()
