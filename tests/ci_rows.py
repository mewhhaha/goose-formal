"""Check serial and parallel row scheduling without running the proof toolchain."""

from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import tempfile
from threading import Barrier
import unittest
from unittest.mock import patch

import row_push as rows


class RowChecks(unittest.TestCase):
    def schedule(self, jobs=None, fail=False):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        work = Path(temporary.name)
        first_three = set()
        barrier = Barrier(3, timeout=10)

        def generate(command, **kwargs):
            selected = json.loads(command[3].read_text())
            first_three.update(r["function"] for r in selected[:3])
            receipts = []
            for request in selected:
                name = request["function"]
                folder = work / ("proof-" + name)
                folder.mkdir()
                (folder / "Model.bend").write_text(name)
                proof = dict(function=name, wasm={}, claims=["append_argument"],
                             contracts={"entry": "contracts" in request},
                             checks=dict.fromkeys(("translation", "preservation", "total", "compiled",
                                                   "certified", "execution", "calls", "satisfiable")))
                receipt = folder / "receipt.json"
                receipt.write_text(json.dumps(proof))
                receipts.append(str(receipt))
            return "\n".join(receipts)

        def mutation(case, folder, name, target):
            if jobs == 3 and name in first_three:
                barrier.wait()
            if fail and name == "life_new_set":
                raise AssertionError("missed rejection")
            (case / "checked").touch(exist_ok=False)

        env = {} if jobs is None else {"CI_ROW_JOBS": str(jobs)}
        with (patch.dict(os.environ, env, clear=True), redirect_stdout(StringIO()),
              patch.object(rows.subprocess, "check_output", generate), patch.object(rows.subprocess, "run"),
              patch.object(rows.capture, "replay_rows"), patch.object(rows, "changed_row_argument"),
              patch.object(rows, "changed_reservation", lambda root, folder: (root / ("short_" + folder.name)).mkdir()),
              patch.object(rows, "capacity", lambda root, folder, name, target: (root / name).mkdir()),
              patch.object(rows, "wrong_body", mutation), patch.object(rows, "fixture_checks") as fixture):
            try:
                rows.machine(work, "compiler", work)
            except Exception:
                fixture.assert_not_called()
                raise
            fixture.assert_called_once_with(work, "compiler")
        names = {request["function"] for request in json.loads((work / "m1.json").read_text())}
        self.assertEqual({file.parent.name for file in work.glob("*/checked")}, names)
        return {p.relative_to(work): p.read_bytes() if p.is_file() else None for p in work.rglob("*")}

    def test_parallel_outputs_match_serial(self):
        self.assertEqual(self.schedule(), self.schedule(3))

    def test_worker_failure_stops_fixture(self):
        with self.assertRaisesRegex(AssertionError, "missed rejection"):
            self.schedule(3, fail=True)

    def test_worker_limit(self):
        for jobs in (0, 4):
            with self.assertRaisesRegex(ValueError, "CI_ROW_JOBS"):
                self.schedule(jobs)

    def test_overlapping_mutation_directories(self):
        selected = [{"function": "new_node"}, {"function": "operation_index"}]
        paths = [Path("first/proof/receipt.json"), Path("second/proof/receipt.json")]
        with self.assertRaisesRegex(ValueError, "overlapping"):
            rows.check_machine_rows(Path("."), selected, paths, 3)


if __name__ == "__main__":
    unittest.main()
