"""Check when a proof search may use the kept terms of an earlier one."""

import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import proof_export


class Exports(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.folder, self.bend, self.runs = root / "proof", root / "bend", 0
        self.folder.mkdir()
        self.bend.write_text("one version")
        self.bend.chmod(0o755)
        (self.folder / "Inspect.bend").write_text("import ./Wasm.bend as W\n")
        (self.folder / "Wasm.bend").write_text("first")
        for name, value in (("STORE", root / "exports"), ("KEPT", 20)):
            patch = mock.patch.object(proof_export, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def run_bend(self, *command, cwd):
        self.runs += 1
        (cwd / "Inspect.bendtt").write_text(f"é {self.runs}")

    def export(self):
        text = proof_export.exported(self.bend, self.run_bend, self.folder)
        (self.folder / "Inspect.bendtt").unlink(missing_ok=True)
        return text

    def test_the_same_files_are_read_once(self):
        self.assertEqual([self.export(), self.export()], ["é 1", "é 1"])

    def test_any_other_input_is_read_again(self):
        self.export()
        (self.folder / "Wasm.bend").write_text("second")
        self.assertEqual(self.export(), "é 2")
        (self.folder / "Target.bend").write_text("")
        self.assertEqual(self.export(), "é 3")
        self.bend.write_text("another version")
        self.assertEqual(self.export(), "é 4")

    def test_bend_can_be_a_command_name(self):
        self.export()
        with mock.patch.dict(os.environ, PATH=str(self.bend.parent)):
            self.bend = "bend"
            self.assertEqual(self.export(), "é 1")

    def test_a_damaged_copy_is_replaced(self):
        self.export()
        saved, = proof_export.STORE.iterdir()
        saved.write_bytes(b"torn")
        self.assertEqual([self.export(), self.export()], ["é 2", "é 2"])

    def test_a_failure_is_not_kept(self):
        def fail(*command, cwd):
            raise ValueError("bend failed")

        with self.assertRaises(ValueError):
            proof_export.exported(self.bend, fail, self.folder)
        self.assertEqual(self.export(), "é 1")

    def test_old_copies_go(self):
        for i in range(30):
            (self.folder / "Wasm.bend").write_text(str(i))
            self.export()
        self.assertLessEqual(len(list(proof_export.STORE.iterdir())), 20)


if __name__ == "__main__":
    unittest.main()
