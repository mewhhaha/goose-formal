"""Check shard transport only. Synthetic bytes never stand in for a proof."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.ci_members import RECEIPT, REQUIRED, WASM, pack, restore
from trusted.kernel import VERDICT, digest


class Delivery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.src, self.dst, self.blobs = [self.work / name for name in ("module", "new", "blobs")]
        self.src.mkdir()
        self.dst.mkdir()
        for folder in self.src, self.dst:
            (folder / WASM).write_bytes(b"local module")
        self.entries = []
        for root, name in enumerate(("first", "second")):
            member = self.src / f"function-{root}"
            member.mkdir()
            hashes = {}
            for filename in REQUIRED:
                data = b"local module" if filename == WASM else filename.encode()
                if filename == "capture.json":
                    data = json.dumps({"root": root}).encode()
                (member / filename).write_bytes(data)
                hashes[filename] = digest(data)
            receipt = dict(format=8, verdict=VERDICT, function=name, wasm={}, artifacts_sha256=hashes)
            raw = json.dumps(receipt).encode()
            (member / RECEIPT).write_bytes(raw)
            self.entries.append(dict(root=root, function=name, receipt_sha256=digest(raw)))
        self.archive = dict(wasm=True, functions=self.entries, wasm_sha256=digest(b"local module"))
        pack(self.src, self.archive, self.blobs)

    def restore(self):
        restore(self.blobs, self.dst, self.entries)

    def test_round_trip(self):
        # The two captures and two receipts are unique. All other files
        # are shared, and the independently built module is never uploaded.
        self.assertEqual(len(list(self.blobs.iterdir())), len(REQUIRED) - 2 + 4)
        self.assertFalse((self.blobs / self.archive["wasm_sha256"]).exists())
        self.restore()
        for path in self.src.rglob("*"):
            if path.is_file():
                self.assertEqual(path.read_bytes(), (self.dst / path.relative_to(self.src)).read_bytes())
        with self.assertRaises(FileExistsError):
            self.restore()
        with self.assertRaises(FileExistsError):
            pack(self.src, self.archive, self.blobs)

    def test_rehash_after_restore(self):
        from tools import ci_compiler
        self.restore()
        folder = self.dst / "function-0"
        receipt = json.loads((folder / RECEIPT).read_bytes())
        ci_compiler.rehash(folder, receipt)
        (folder / "Proof.bendtt").write_bytes(b"changed after restoration")
        with self.assertRaisesRegex(ValueError, "assembled artifacts"):
            ci_compiler.rehash(folder, receipt)

    def test_inventory(self):
        for entries in ([], self.entries[:1], self.entries * 2,
                        [dict(self.entries[0], root=True)], [dict(self.entries[0], receipt_sha256="../other")]):
            with self.assertRaises(ValueError):
                restore(self.blobs, self.dst, entries)
        (self.blobs / ("0" * 64)).write_bytes(b"unexpected")
        with self.assertRaisesRegex(ValueError, "unexpected"):
            self.restore()

    def test_changed_and_missing_blobs(self):
        book = self.blobs / digest(b"Proof.bendtt")
        book.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            self.restore()
        self.assertFalse((self.dst / "function-0" / RECEIPT).exists())
        book.unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.restore()

    def test_changed_receipt(self):
        (self.blobs / self.entries[0]["receipt_sha256"]).write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            self.restore()

    def test_wrong_root(self):
        self.entries[0]["root"] = 2
        with self.assertRaisesRegex(ValueError, "capture root"):
            self.restore()
        self.assertFalse((self.dst / "function-2" / RECEIPT).exists())

    def test_duplicate_key(self):
        raw = (self.src / "function-0" / RECEIPT).read_bytes()
        changed = b'{"format":8,' + raw[1:]
        self.entries[0]["receipt_sha256"] = digest(changed)
        (self.blobs / digest(changed)).write_bytes(changed)
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            self.restore()

    def test_unexpected_member_file(self):
        (self.src / "function-0" / "extra").write_bytes(b"unexpected")
        with self.assertRaisesRegex(ValueError, "artifact inventory"):
            pack(self.src, self.archive, self.work / "other")

    def test_changed_local_module(self):
        (self.dst / WASM).write_bytes(b"different build")
        with self.assertRaisesRegex(ValueError, "different Wasm"):
            self.restore()

    def test_corrupt_second_copy(self):
        (self.src / "function-1" / "Proof.bendtt").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            pack(self.src, self.archive, self.work / "other")

    def test_invalid_names_even_in_rehashed_receipt(self):
        raw = (self.src / "function-0" / RECEIPT).read_bytes()
        for name in ("../other", "/absolute", r"..\other", ".", "", RECEIPT, "x" * 251 + ".bend"):
            receipt = json.loads(raw)
            receipt["artifacts_sha256"][name] = digest(b"Proof.bendtt")
            changed = json.dumps(receipt).encode()
            self.entries[0]["receipt_sha256"] = digest(changed)
            (self.blobs / digest(changed)).write_bytes(changed)
            with self.assertRaisesRegex(ValueError, "artifact name"):
                self.restore()

    def test_links(self):
        external = self.work / "external"
        external.mkdir()
        (self.dst / "function-0").symlink_to(external)
        with self.assertRaises(FileExistsError):
            self.restore()
        self.assertFalse(list(external.iterdir()))
        book = self.blobs / digest(b"Proof.bendtt")
        target = book.rename(external / "book")
        book.symlink_to(target)
        (self.dst / "function-0").unlink()
        with self.assertRaises(OSError):
            self.restore()
        link = self.work / "link"
        link.symlink_to(self.work)
        with self.assertRaises(OSError):
            pack(self.src, self.archive, link / "outside")
        self.assertFalse((self.work / "outside").exists())


if __name__ == "__main__":
    unittest.main()
