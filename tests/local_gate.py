"""Check how the local gate shares verdicts and picks its quick checks."""

from concurrent.futures import ThreadPoolExecutor
import io
import os
from pathlib import Path
import shutil
import signal
import sys
import tarfile
import tempfile
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import check

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ci_memo, local_gate
from trusted.kernel import digest

KEY = "a" * 64


class SharedVerdicts(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.shared, self.records = self.work / "shared", self.work / "records"
        self.records.mkdir()
        self.data = ci_memo.pack(KEY, 0, ci_memo.VERDICT, b"", b"book", Path("/here"))

    def store(self, name):
        return self.work / name / "store"

    def pull(self, name):
        self.store(name).parent.mkdir(exist_ok=True)
        return local_gate.pull(self.shared, self.store(name))

    def test_round_trip_reads_each_pack_once(self):
        (self.records / KEY).write_bytes(self.data)
        self.pull("author")
        local_gate.push(self.shared, self.records, self.store("author"))
        self.assertEqual(self.pull("reader"), 1)
        self.assertEqual((self.store("reader") / KEY).read_bytes(), self.data)
        self.assertEqual(ci_memo.lookup([self.store("reader")], KEY, Path("/there"))[3], b"book")
        self.assertEqual(self.pull("reader"), 0)
        self.assertEqual(self.pull("author"), 0)

    def add(self, members, name=None):
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode="w") as pack:
            for item, content in members:
                info = tarfile.TarInfo(item)
                info.size = len(content)
                pack.addfile(info, io.BytesIO(content))
        self.shared.mkdir(exist_ok=True)
        (self.shared / f"{name or digest(data.getvalue())}.tar").write_bytes(data.getvalue())

    def test_incomplete_and_damaged_packs_are_skipped(self):
        self.add([(KEY, self.data)], name="b" * 64)
        self.assertEqual(self.pull("reader"), 0)
        self.add([("c" * 64, self.data)])  # The seal belongs to another key.
        self.add([(KEY, self.data[:-1])])
        self.assertEqual(self.pull("reader"), 0)
        self.assertEqual(list(self.store("reader").iterdir()), [])

    def test_unexpected_names_never_leave_the_store(self):
        self.add([("../../outside", self.data), ("/tmp/" + KEY, self.data), (KEY, self.data)])
        self.assertEqual(self.pull("reader"), 1)
        self.assertEqual([p.name for p in self.store("reader").iterdir()], [KEY])
        self.assertFalse((self.work / "outside").exists())


class Results(unittest.TestCase):
    def test_failed_publication_leaves_only_the_previous_result(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            old = local_gate.publish(folder, "compiler-1.", b"result")
            with patch.object(os, "replace", side_effect=OSError("disk full")), self.assertRaises(OSError):
                local_gate.publish(folder, "compiler-1.", b"retry")
            self.assertEqual(list(folder.iterdir()), [folder / old])
            self.assertEqual(list(local_gate.find(folder, "compiler-1.")), [b"result"])

    def test_results_need_a_complete_copy(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / "results"
            self.assertEqual(list(local_gate.find(folder, "compiler-1.")), [])
            name = local_gate.publish(folder, "compiler-1.", b"result")
            self.assertEqual(list(local_gate.find(folder, "compiler-1.")), [b"result"])
            self.assertEqual(list(local_gate.find(folder, "compiler-1")), [])
            (folder / name).write_bytes(b"resul")
            self.assertEqual(list(local_gate.find(folder, "compiler-1.")), [])


class Machines(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.results = Path(temp.name)

    def scheduler(self, token, stop=False):
        args = SimpleNamespace(stop=stop, jobs=1, cache=self.results, shared=self.results, logs=self.results)
        gate = local_gate.Gate(args, {}, "commit", "tree")
        gate.results, gate.token, gate.settle, gate.binding = self.results, token, 0, {}
        gate.lanes = {"compiler": ["compiler-1", "compiler-2"], "regression": ["regression-core", "regression-examples-1"]}
        return gate

    def machine(self, token, stop=False):
        gate = self.scheduler(token, stop)
        gate.done = []

        def shard(name):
            gate.done.append(name)
            local_gate.publish(self.results, f"{name}.", name.encode())
            gate.here += 1

        gate.shard = shard
        return gate

    def test_one_machine_runs_everything_with_examples_last(self):
        gate = self.machine("a")
        self.assertTrue(gate.share_work())
        self.assertEqual(gate.done, ["regression-core", "compiler-1", "compiler-2", "regression-examples-1"])
        self.assertEqual(list((self.results / "claims").iterdir()), [])

    def test_polling_rechecks_even_the_last_byte_without_loading_the_result(self):
        gate = self.scheduler("a")
        shard = "compiler-1"
        data = b"a" * (2 ** 20) + b"b"
        path = self.results / local_gate.publish(self.results, f"{shard}.", data)
        # A damaged copy can sort before a valid one.
        (self.results / f"{shard}.{'0' * 64}.tar").write_bytes(data)
        stamp = path.stat()
        with patch.object(Path, "read_bytes", side_effect=AssertionError("loaded the whole archive")):
            self.assertNotIn(shard, gate.missing())
            self.assertFalse(gate.claim(shard))
            with path.open("r+b") as out:
                out.seek(-1, 2)
                out.write(b"c")
            os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            self.assertIn(shard, gate.missing())
        self.assertIsNone(gate.finished(shard))
        path.write_bytes(data)
        self.assertNotIn(shard, gate.missing())
        self.assertEqual(gate.finished(shard), data)

    def test_requested_shard_and_final_check_reject_a_damaged_result(self):
        gate = self.scheduler("a")
        args = SimpleNamespace(quick=False, status=False, shards=["compiler-1"])
        path = self.results / local_gate.publish(self.results, "compiler-1.", b"result")
        with patch.object(gate, "prepare"), patch.object(gate, "shard", return_value=False) as run:
            with patch.object(Path, "read_bytes", side_effect=AssertionError("loaded the whole archive")):
                self.assertEqual(local_gate.execute(args, gate), (True, "compiler-1"))
                run.assert_not_called()
                path.write_bytes(b"resul")
                self.assertEqual(local_gate.execute(args, gate), (False, "compiler-1"))
                run.assert_called_once_with("compiler-1")
        with patch.object(local_gate, "WORK", self.results):
            self.assertFalse(gate.final("compiler", args.shards))

    def test_completed_shards_are_scanned_once_for_the_final_report(self):
        gate = self.machine("a")
        for shard in local_gate.order(gate.lanes):
            local_gate.publish(self.results, f"{shard}.", shard.encode())
        with patch.object(gate, "missing", wraps=gate.missing) as scans:
            self.assertTrue(gate.share_work())
        self.assertEqual(gate.done, [])
        self.assertEqual(gate.others, 4)
        self.assertEqual(scans.call_count, 2)  # One worker poll and one final report.

    def test_a_claimed_shard_is_left_alone_and_examples_wait(self):
        first, second = self.machine("a"), self.machine("b")
        self.assertEqual([first.next()[0], second.next()[0], first.next()[0]],
                         ["regression-core", "compiler-1", "compiler-2"])
        self.assertEqual(second.next(), (None, True))
        for name in ("compiler-1", "compiler-2"):
            first.shard(name)
        self.assertEqual(second.next(), ("regression-examples-1", True))

    def test_an_abandoned_claim_expires(self):
        self.assertTrue(self.machine("a").claim("compiler-1"))
        self.assertFalse(self.machine("b").claim("compiler-1"))
        (self.results / "claims/compiler-1.a").write_text("0")
        self.assertTrue(self.machine("b").claim("compiler-1"))

    def test_long_shard_keeps_its_claim_until_publication(self):
        owner, peer = self.machine("a"), self.machine("b")
        owner.lanes = peer.lanes = {"compiler": ["compiler-1"], "regression": []}
        path = self.results / "claims/compiler-1.a"
        publish = owner.shard
        now = 1000

        def long_check(shard):
            nonlocal now
            for _ in range(4):
                # Advance the claim clock by half a lease. Synchronize on
                # publication so a slow runner cannot advance past a renewal.
                now += local_gate.CLAIM_SECONDS / 2
                self.assertEqual(peer.next(), (None, True))
                deadline = time.monotonic() + 5
                while float(path.read_text()) != now:
                    self.assertLess(time.monotonic(), deadline, "claim was never renewed")
                    time.sleep(0.005)
                self.assertIsNone(peer.finished(shard))
            publish(shard)

        owner.shard = long_check
        clock = SimpleNamespace(time=lambda: now, sleep=time.sleep)
        with patch.object(local_gate, "time", clock), patch.object(local_gate, "CLAIM_SECONDS", 0.125):
            self.assertTrue(owner.share_work())
        self.assertEqual(peer.next(), (None, False))
        self.assertEqual(peer.finished("compiler-1"), b"compiler-1")
        self.assertEqual(list(path.parent.iterdir()), [])

    def test_interrupted_renewal_preserves_the_expiring_timestamp(self):
        owner, peer = self.machine("a"), self.machine("b")
        self.assertTrue(owner.claim("compiler-1"))
        path = self.results / "claims/compiler-1.a"
        stamp = path.read_text()
        with patch.object(Path, "replace", side_effect=OSError("interrupted")):
            with self.assertRaisesRegex(OSError, "interrupted"):
                local_gate.write_claim(path)
        self.assertEqual(list(path.parent.iterdir()), [path])
        self.assertEqual(path.read_text(), stamp)
        with patch.object(time, "time", return_value=float(stamp) + local_gate.CLAIM_SECONDS):
            self.assertTrue(peer.claim("compiler-1"))

    def test_a_failure_ends_the_work_and_is_reported(self):
        gate = self.machine("a")
        (self.results / "compiler-1.failed.log").write_text("wrong proof")
        self.assertFalse(gate.share_work())
        self.assertNotIn("compiler-1", gate.done)
        self.assertIn("regression-examples-1", gate.done)

    def test_peers_see_only_complete_failure_logs(self):
        gate, peer = self.scheduler("a"), self.scheduler("b", stop=True)
        name = "compiler-1"
        log = self.results / f"{name}.failed.log"
        gate.run = lambda *args: False
        with patch.object(local_gate, "WORK", self.results):
            (self.results / f"{name}.log").write_bytes(b"first failure")
            self.assertFalse(gate.shard(name))
            self.assertEqual(peer.failures(), {name})
            self.assertEqual(peer.next(), (None, False))
            (self.results / f"{name}.log").write_bytes(b"second failure")
            with patch.object(os, "replace", side_effect=OSError("disk full")):
                self.assertFalse(gate.shard(name))
        self.assertEqual(log.read_bytes(), b"first failure")
        self.assertEqual(list(self.results.glob(".*")), [])

    def test_unpublished_result_or_failure_is_not_run_again_by_this_machine(self):
        for passed in (True, False):
            for stop in (True, False):
                with self.subTest(passed=passed, stop=stop):
                    gate = self.scheduler("a", stop)
                    gate.lanes = {"compiler": ["compiler-1", "compiler-2"], "regression": []}
                    attempts = []

                    def run(name, command, env):
                        self.assertNotIn(name, attempts)
                        attempts.append(name)
                        (self.results / f"{name}.log").write_text("stage log")
                        (Path(env["RUNNER_TEMP"]) / "outgoing" / f"1-1-{name}").mkdir(parents=True)
                        Path(env["GITHUB_OUTPUT"]).write_text("output")
                        return passed

                    def partial_copy(log, out):
                        out.write(log.read(1))
                        raise OSError("disk full")

                    gate.run = run
                    with patch.object(local_gate, "WORK", self.results), \
                            patch.object(local_gate, "publish", side_effect=OSError("disk full")), \
                            patch.object(shutil, "copyfileobj", side_effect=partial_copy):
                        self.assertFalse(gate.share_work())
                    self.assertEqual(attempts, ["compiler-1"] if stop else gate.lanes["compiler"])
                    self.assertEqual(gate.missing(), gate.lanes["compiler"])
                    self.assertEqual(list((self.results / "claims").iterdir()), [])
                    self.assertEqual(list(self.results.glob(".*")), [])
                    peer = self.scheduler("b")
                    peer.lanes = gate.lanes
                    self.assertEqual(peer.failures(), set())
                    self.assertEqual(peer.next(), ("compiler-1", True))
                    (self.results / "claims/compiler-1.b").unlink()

    def test_a_failure_published_while_claiming_changes_the_assignment(self):
        for failed, stop, expected in (("compiler-1", False, ("compiler-2", True)),
                                       ("compiler-2", True, (None, False))):
            with self.subTest(failed=failed, stop=stop):
                gate = self.scheduler("a", stop)
                gate.lanes = {"compiler": ["compiler-1", "compiler-2"], "regression": []}
                log = self.results / f"{failed}.failed.log"
                with patch.object(local_gate.time, "sleep", side_effect=lambda _: log.write_text("wrong proof")):
                    self.assertEqual(gate.next(), expected)
                self.assertFalse(gate.claim_path("compiler-1").exists())
                gate.claim_path("compiler-2").unlink(missing_ok=True)
                log.unlink()

    def test_stop_sees_a_local_publication_error_while_claiming(self):
        gate = self.scheduler("a", stop=True)
        gate.lanes = {"compiler": ["compiler-1", "compiler-2"], "regression": []}
        gate.run = lambda *args: False  # The failed stage left no log to share.

        def settle(_):
            self.assertFalse(pool.submit(gate.shard, "compiler-2").result(timeout=5))

        with ThreadPoolExecutor(1) as pool, patch.object(local_gate, "WORK", self.results), \
                patch.object(local_gate.time, "sleep", side_effect=settle):
            self.assertEqual(gate.next(), (None, False))
        self.assertEqual(gate.unshared, {"compiler-2"})
        self.assertEqual(list((self.results / "claims").iterdir()), [])

    def test_stopping_ends_every_worker_and_releases_the_claim(self):
        gate, marker = self.machine("a"), self.results / "worker"

        def shard(name):
            # The stage's own child must not survive either.
            code = gate.launch(["sh", "-c", f"sleep 60 & echo $! > {marker}; wait"])
            self.assertEqual(code, -signal.SIGKILL)

        def stop():
            while not (marker.exists() and marker.read_text().strip()):
                time.sleep(0.01)
            gate.stop()

        gate.shard = shard
        threading.Thread(target=stop).start()
        with self.assertRaisesRegex(SystemExit, "Stopped"):
            gate.share_work()
        self.assertEqual(list((self.results / "claims").iterdir()), [])
        stat = Path(f"/proc/{marker.read_text().strip()}/stat")
        deadline = time.monotonic() + 5
        while stat.exists() and stat.read_text().rsplit(")", 1)[1].split()[0] != "Z":
            self.assertLess(time.monotonic(), deadline, "a worker outlived the gate")
            time.sleep(0.01)


class ExtractorReleases(unittest.TestCase):
    def test_only_downloads_survive_the_private_checkout(self):
        with tempfile.TemporaryDirectory() as work:
            root, checkout = Path(work) / "working tree", Path(work) / "temporary"
            local_gate.extractor_releases(root, checkout)
            archive = checkout / "build/releases/tool.tar.gz"
            archive.write_bytes(b"download")
            (checkout / "build/extract-wtime").write_bytes(b"private build")
            shutil.rmtree(checkout)
            self.assertEqual((root / "build/releases/tool.tar.gz").read_bytes(), b"download")
            (root / "build/extract-wtime").write_bytes(b"other build")
            local_gate.extractor_releases(root, checkout)
            self.assertEqual(archive.read_bytes(), b"download")
            self.assertFalse((checkout / "build/extract-wtime").exists())


class WorkerCounts(unittest.TestCase):
    def test_local_limits_match_the_regression_workers(self):
        for cpus, proofs, checks, rows in ((None, 1, 1, 1), (1, 1, 1, 1), (2, 2, 2, 2),
                                           (4, 4, 4, 3), (5, 5, 4, 3), (32, 32, 4, 3)):
            with self.subTest(cpus=cpus), patch.object(os, "cpu_count", return_value=cpus):
                env = local_gate.environment()
                self.assertEqual(env["GOOXEDO_JOBS"], str(proofs))
                self.assertEqual(env["CI_ROW_JOBS"], str(rows))
                with patch.dict(os.environ, env, clear=True):
                    self.assertEqual(check.check_jobs(), checks)


class QuickChecks(unittest.TestCase):
    def test_same_list_as_the_hosted_gate(self):
        names = local_gate.quick_tests(ROOT)
        self.assertIn("tests/ci_memo.py", names)
        self.assertIn("tests/local_gate.py", names)
        self.assertEqual(len(names), len(set(names)))
        self.assertTrue(all((ROOT / name).is_file() for name in names))


if __name__ == "__main__":
    unittest.main()
