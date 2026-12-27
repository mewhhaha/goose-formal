"""Check the first-failure report without a compiler or proof kernel."""

from contextlib import redirect_stderr
import csv
import io
import json
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import try_proofs as tries


class Attempts(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.directory = Path(work.name)

    def test_module_must_stay_inside_selfhost(self):
        tree = self.directory / "selfhost"
        tree.mkdir()
        (tree / "link").symlink_to(self.directory)
        inputs = self.directory / "input.csv"
        for path in ("/tmp/test.goose", "../test.goose", "link/test.goose"):
            with self.subTest(path=path):
                inputs.write_text(f"function,module\ntest,{path}\n")
                with redirect_stderr(io.StringIO()) as errors, self.assertRaises(SystemExit), patch.object(tries, "command"):
                    tries.main([str(inputs), "--out", str(self.directory / "work"), "--selfhost", str(tree)])
                self.assertIn("row 2: expected a module relative to and inside", errors.getvalue())

    def test_isolate_extraction_and_proof_failures(self):
        def read(source, requests, optimization):
            self.assertEqual(optimization, 2)
            if any(r.function == "decode" for r in requests):
                raise ValueError("unknown instruction\r\nnext line")
            return [(r.function,) for r in requests]

        def verify(name, proofs, archive):
            self.assertIsNone(proofs)
            if name == "search":
                raise ValueError("branch budget exhausted")
            member = archive / "function-3"
            member.mkdir()
            (member / "PROOF.bend").write_bytes(b"abc")
            if name == "large":
                (member / "BACKEND.bend").write_bytes(b"x")
                raise ValueError("bend failed\nsee detail")
            if name == "passed":
                (member / "receipt.json").write_text("{}")

        cli = SimpleNamespace(BUILD=self.directory, Request=lambda function, module: SimpleNamespace(
            function=function, module=module), extract_many=read, verify=verify, LARGE_PROOF=3)
        names = ["search", "decode", "large", "absent", "passed", "report"]
        inputs, out = self.directory / "input.csv", self.directory / "out"
        inputs.write_text("function,module\n" + "".join(f"{n},test.goose\n" for n in names))
        failures = {"report": "ends at a call\nof diagnose"}
        with patch.object(tries, "command", return_value=cli), patch.object(tries, "preflight", return_value=failures):
            self.assertEqual(tries.main([str(inputs), "--out", str(out)]), 1)
        with (out / "report.csv").open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual([r["function"] for r in rows], names)
        self.assertEqual([r["status"] for r in rows], ["search", "extract", "check", "error", "receipt", "preflight"])
        self.assertEqual(len((out / "report.csv").read_text().splitlines()), len(names) + 1)
        self.assertTrue(all(row["limit_seconds"] == "120" for row in rows))
        self.assertEqual(rows[1]["reason"], "unknown instruction")
        self.assertEqual(rows[2]["reason"], "bend failed")
        self.assertEqual(rows[2]["bytes"], "4")
        self.assertEqual(rows[2]["large"], "True")
        self.assertEqual(rows[4]["large"], "False")
        self.assertFalse((out / "report").exists())
        self.assertIn("see detail", (out / "large/log").read_text())

    def test_preflight_reports_only_the_failed_request(self):
        source = self.directory / "main.goose"
        names = ["bad_source", "report", "bad_target", "bad_goose", "ok"]
        requests = [SimpleNamespace(function=n, module=source) for n in names]

        def read(name, params, index):
            if name == "bad_source":
                raise ValueError("unsupported term")
            return SimpleNamespace(name=name, report={} if name == "report" else None, reporter="diagnose",
                                   reading="=", evidence={"root": 9})

        def decode(tables, captured, path, indices, module):
            self.assertIn(captured.name, ["bad_target", "bad_goose", "ok"])
            if captured.name == "bad_target":
                raise ValueError("unsupported target")

        def compile(compiler, *args, **kwargs):
            if compiler == "make":
                return
            args[-1].write_bytes(b"wasm")
            args[-3].write_text("{}")

        ir = json.dumps({"sources": [str(source)]})
        cli = SimpleNamespace(compiler=lambda: ("goosew", None), checked_ir=lambda *_: ([], [], ir),
                              Selector=lambda tables: SimpleNamespace(read=read), layout=lambda data: None,
                              run=compile, checked_indices=lambda *_: None, decode=decode,
                              extractor=SimpleNamespace(command=lambda size: [ROOT / "build/extract"]))
        result = SimpleNamespace(returncode=1, stderr=b"expected a loop")
        with patch.object(tries.subprocess, "run", return_value=result) as invoke:
            failures = tries.preflight(cli, source, requests, ["bad_goose"])
        invoke.assert_called_once_with([ROOT / "build/extract", "bad_goose", "=9"], input=ir, capture_output=True)
        self.assertEqual(failures, {"bad_source": "unsupported term", "report": "ends at an unproved call of diagnose",
                                    "bad_target": "unsupported target", "bad_goose": "expected a loop"})

    def test_isolated_members_still_run_in_order(self):
        requests = [SimpleNamespace(function=n) for n in ("a", "b", "c")]
        calls = []

        def read(source, selected, optimization):
            names = [r.function for r in selected]
            calls.append(names)
            return names
        with patch.object(tries, "preflight", return_value={}):
            rows = list(tries.extract(SimpleNamespace(extract_many=read), None, requests, ["b"]))
        self.assertEqual([name for _, name in rows], ["a", "b", "c"])
        self.assertEqual(calls, [["a", "b", "c"]])

    def test_no_batch_for_an_empty_selection(self):
        self.assertEqual(list(tries.batch(None, None, [])), [])

    def test_timeout_is_inconclusive_even_with_a_receipt(self):
        folder = self.directory / "function-3"
        folder.mkdir()
        (folder / "receipt.json").write_text("{}")
        self.assertEqual(tries.outcome(SimpleNamespace(LARGE_PROOF=3), self.directory, None),
                         ("timeout", 0, False, "inconclusive"))

    def test_timeout_stops_the_child_process_too(self):
        file = self.directory / "pipe"
        os.mkfifo(file)

        started = self.directory / "started"
        context = tries.get_context("fork")
        ready = context.Event()

        def hang():
            with file.open("wb") as stream:
                child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(20)"], stdout=stream)
                path = Path(tempfile.mkdtemp())
                self.assertEqual(os.environ["TMPDIR"], str(path.parent))
                started.write_text(str(path))
                ready.set()
                child.wait()

        # Expire the real deadline only after a descendant holds the pipe.
        # A loaded runner can take longer to start the child than to time out.
        class Worker(context.Process):
            def join(self, timeout=None):
                if timeout is not None and not ready.wait(15):
                    raise TimeoutError("worker did not launch its child")
                return super().join(timeout)

        with open(os.open(file, os.O_RDONLY | os.O_NONBLOCK), "rb") as reader:
            with patch.object(context, "Process", Worker):
                self.assertIsNone(tries.run(hang, 0))
            self.assertFalse(Path(started.read_text()).exists())
            # EOF arrives only after both processes close the pipe.
            self.assertTrue(select.select([reader], [], [], 5)[0], "a child process still holds the pipe")
            self.assertEqual(reader.read(1), b"")

    def test_killed_worker_is_not_a_timeout(self):
        self.assertEqual(tries.run(lambda: os.kill(os.getpid(), signal.SIGKILL), 3), -signal.SIGKILL)


if __name__ == "__main__":
    unittest.main()
