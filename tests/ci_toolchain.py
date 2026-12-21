"""Test tool delivery with inert bytes. No downloaded tool is executed."""

import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import ci_toolchain as ci


class ToolDelivery(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.work = work = Path(self.tmp.name)
        root, goose = work / "formal", work / "goose"
        self.enterContext(patch.multiple(ci, ROOT=root, GOOSE=goose, BIN=goose / "build/bin"))
        self.enterContext(patch.dict(os.environ, CI_CONTEXT_SHA256="1" * 64, GOOSE_REVISION="2" * 40,
                                     CI_BOOTSTRAP="serial",
                                     GITHUB_OUTPUT=str(work / "out"), GITHUB_ENV=str(work / "env"),
                                     GITHUB_PATH=str(work / "path")))
        self.stage, self.bundle = work / "producer", work / "bundle"
        for name in (ci.REQUIRED - {"goosew", "extract"}) | {"bend/bend2/effs/write.js"}:
            path = self.stage / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(name.encode())
        for name in (*ci.EXTRACT, "tools/ci-bend.sh", "build/extract"):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(name.encode())
        for folder in (goose / "selfhost", goose / "stdlib", ci.BIN / "stdlib"):
            folder.mkdir(parents=True)
            (folder / "main.goose").write_bytes(b"source")
        (ci.BIN / "goosew").write_bytes(b"compiler")
        self.std = ci.files(goose / "stdlib")
        report = dict(fixed_point=True, compiler_sha256=ci.digest(b"compiler"),
                      source_sha256=ci.hashes(self.std), stdlib_sha256=ci.hashes(self.std))
        (goose / "build/toolchain.json").write_text(json.dumps(report))
        ci.pack(self.stage, self.bundle, self.std)
        os.environ["CI_TOOLS_SHA256"] = (work / "out").read_text().strip().removeprefix("digest=")

    def fresh_checkout(self):
        (ci.GOOSE / "build").rename(self.stage / "bootstrap")
        (ci.ROOT / "build").rename(self.stage / "formal-build")

    def test_round_trip(self):
        with self.assertRaises(FileExistsError):
            ci.pack(self.stage, self.bundle, self.std)
        ci.pack(self.stage, self.work / "second", self.std)
        self.assertEqual(ci.files(self.bundle), ci.files(self.work / "second"))
        self.assertNotIn(str(self.work), (self.bundle / "index.json").read_text())
        self.fresh_checkout()
        ci.restore(self.work, self.bundle, self.std)
        self.assertEqual(ci.files(ci.BIN / "stdlib"), self.std)
        for tool in (ci.BIN / "goosew", ci.ROOT / "build/extract", self.work / "bendtt", self.work / "bend/bin/bend"):
            self.assertEqual(tool.stat().st_mode & 0o777, 0o700)
        self.assertEqual((self.work / "bend/bend2/base.bend").stat().st_mode & 0o777, 0o600)
        self.assertEqual((self.work / "path").read_text().strip(), str(self.work / "bend/bin"))
        self.assertIn(f"BENDTT={self.work}/bendtt", (self.work / "env").read_text())

    def test_reject_before_install(self):
        self.fresh_checkout()

        def reject():
            with self.assertRaises((ValueError, OSError)):
                ci.restore(self.work, self.bundle, self.std)
            self.assertFalse(any((self.work / p).exists() for p in ("bend", "bendtt", "goose/build", "formal/build", "env", "path")))

        for key, value in (("CI_CONTEXT_SHA256", "3" * 64), ("CI_TOOLS_SHA256", "4" * 64),
                           ("CI_BOOTSTRAP", "split"), ("CI_BOOTSTRAP", "invalid")):
            with patch.dict(os.environ, {key: value}):
                reject()
        for path in (ci.ROOT / "src/ir.goose", ci.GOOSE / "selfhost/main.goose", self.bundle / "index.json"):
            original = path.read_bytes()
            path.write_bytes(b"changed")
            reject()
            path.write_bytes(original)
        extra = self.bundle / "extra"
        extra.touch()
        reject()
        extra.unlink()
        blob = self.bundle / ci.digest(b"compiler")
        blob.write_bytes(b"changed")
        reject()
        blob.unlink()
        reject()
        blob.symlink_to(self.stage / "bootstrap/bin/goosew")
        reject()
        blob.unlink()
        os.mkfifo(blob)
        reject()

    def test_bootstrap_mismatch(self):
        (ci.BIN / "goosew").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "bootstrap"):
            ci.pack(self.stage, self.work / "second", self.std)

    def test_split_binding(self):
        os.environ["CI_BOOTSTRAP"] = "split"
        target = self.work / "split"
        for value in ("", "5" * 64):
            with patch.dict(os.environ, CI_SPLIT_SHA256=value), self.assertRaisesRegex(ValueError, "bootstrap"):
                ci.pack(self.stage, target, self.std)
        os.environ["CI_SPLIT_SHA256"] = ci.digest(b"compiler")
        ci.pack(self.stage, target, self.std)
        os.environ["CI_TOOLS_SHA256"] = ci.digest((target / "index.json").read_bytes())
        self.fresh_checkout()
        with patch.dict(os.environ, CI_BOOTSTRAP="serial"), self.assertRaisesRegex(ValueError, "inputs"):
            ci.restore(self.work, target, self.std)
        ci.restore(self.work, target, self.std)


if __name__ == "__main__":
    unittest.main()
