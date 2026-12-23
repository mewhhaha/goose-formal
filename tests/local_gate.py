"""Check how the local gate shares verdicts and picks its quick checks."""

import io
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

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


class Parts(unittest.TestCase):
    def test_parts_cover_every_shard_once(self):
        lanes = dict(compiler=[f"compiler-{i}" for i in range(9)], regression=[f"regression-{i}" for i in range(11)])
        for parts in (1, 3, 10, 25):
            names = [name for part in range(1, parts + 1) for name in local_gate.split(lanes, part, parts)]
            self.assertEqual(sorted(names), sorted(sum(lanes.values(), [])))

    def test_results_need_a_complete_copy(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / "results"
            self.assertEqual(list(local_gate.find(folder, "compiler-1.")), [])
            name = local_gate.publish(folder, "compiler-1.", b"result")
            self.assertEqual(list(local_gate.find(folder, "compiler-1.")), [b"result"])
            self.assertEqual(list(local_gate.find(folder, "compiler-1")), [])
            (folder / name).write_bytes(b"resul")
            self.assertEqual(list(local_gate.find(folder, "compiler-1.")), [])


class QuickChecks(unittest.TestCase):
    def test_same_list_as_the_hosted_gate(self):
        names = local_gate.quick_tests(ROOT)
        self.assertIn("tests/ci_memo.py", names)
        self.assertIn("tests/local_gate.py", names)
        self.assertEqual(len(names), len(set(names)))
        self.assertTrue(all((ROOT / name).is_file() for name in names))


if __name__ == "__main__":
    unittest.main()
