"""Exercise verdict reuse with small scripts in place of Bend and BendTT."""

import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ci_memo as memo

# Count real runs outside the inputs. Print the absolute working directory,
# like Bend's diagnostics, and call the configured checker like --verdict.
BEND = """#!/bin/bash
echo bend >> "$COUNT"
if [[ -v KILL ]]; then kill -9 $$; fi
if [[ $2 == -o ]]; then echo "book $(cat "$1")" > "$3"; exit 0; fi
if grep -q wrong "$1"; then echo "SOME PROOFS FAIL"; echo "Location: --> $PWD/$1" >&2; exit 1; fi
if grep -q overflow "$1"; then echo "SOME PROOFS FAIL"; echo "Error: the machine stack overflowed"; exit 1; fi
if grep -q crash "$1"; then echo crashed >&2; exit 1; fi
echo "book $(cat "$1")" > "$SCRATCH"
"$BENDTT" "$SCRATCH"
"""
KERNEL = """#!/bin/bash
echo kernel >> "$COUNT"
grep -q crash "$1" && exit 1
grep -q reject "$1" && { printf "SOME PROOFS FAIL\\nIn x:\\nexpected: a\\n"; exit 1; }
echo "ALL PROOFS CHECK"
"""


class Memo(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.temp = self.root / "runner"
        (self.temp / "bend/bin").mkdir(parents=True)
        (self.temp / "bend/bend2").mkdir()
        (self.temp / "bend/bend2/base.bend").write_text("base")
        for path, text in ((self.temp / "bend/bin/bend", BEND), (self.temp / "bendtt", KERNEL)):
            path.write_text(text)
            path.chmod(0o700)
        memo.install(self.temp)
        self.new, self.store = self.root / "new", self.root / "store"
        self.new.mkdir()
        self.store.mkdir()
        self.count = self.root / "count"
        self.env = dict(PATH=f"{self.temp}/bend/bin:{os.environ['PATH']}", BENDTT=str(self.temp / "bendtt"),
                        COUNT=str(self.count), SCRATCH=str(self.root / "scratch"), CI_MEMO_NEW=str(self.new),
                        CI_MEMO_STORE=str(self.store), CI_MEMO_REUSE="true")
        self.serial = 0

    def folder(self, **files):
        self.serial += 1
        folder = self.root / f"case{self.serial}"
        folder.mkdir()
        for name, text in (dict(Verify="import Base\nimport ./Model.bend as Model\n", Model="import Base\n") | files).items():
            (folder / f"{name}.bend").write_text(text)
        return folder

    def bend(self, folder, *args, **env):
        self.count.write_text("")
        result = subprocess.run(["bend", *(args or ("Verify.bend", "--verdict"))], cwd=folder, env=self.env | env,
                                capture_output=True, text=True)
        self.runs = self.count.read_text().split()
        return result

    def test_reuses_only_identical_inputs(self):
        first = self.bend(self.folder())
        self.assertEqual((first.returncode, first.stdout, self.runs), (0, "ALL PROOFS CHECK\n", ["bend", "kernel"]))
        again = self.bend(self.folder())
        self.assertEqual((again.returncode, again.stdout, self.runs), (0, first.stdout, []))
        # A transitive import, a new sibling and another setting each miss.
        self.bend(self.folder(Model="import Base\n# changed\n"))
        self.assertIn("bend", self.runs)
        self.bend(self.folder(LAWS="import Base\n"))
        self.assertIn("bend", self.runs)
        for name in ("BEND_CUSTOM", *memo.SETTINGS):
            self.bend(self.folder(), **{name: "1"})
            self.assertIn("bend", self.runs)

    def test_nightly_records_without_reading(self):
        for _ in range(2):
            self.bend(self.folder(), CI_MEMO_REUSE="false")
            self.assertEqual(self.runs, ["bend", "kernel"])
        self.assertEqual(len(list(self.new.iterdir())), 2)

    def test_nightly_checks_once(self):
        # The workflow puts only the verdicts of the same run into its store.
        for expected in (["bend", "kernel"], []):
            self.assertEqual(self.bend(self.folder(), CI_MEMO_REUSE="run").returncode, 0)
            self.assertEqual(self.runs, expected)

    def fast(self, answer="0, servers.VERDICT, b''"):
        """Stand in for the client that tools/ci_fast.py puts beside its servers."""
        self.serial += 1
        folder = self.root / f"fast{self.serial}"
        folder.mkdir()
        (folder / "settings.json").write_text(answer)
        (folder / "ci_fast.py").write_text(f"""
import os
import types
servers = types.SimpleNamespace(VERDICT=b'ALL PROOFS CHECK\\n')
def settle(folder, kind, args, cwd, env, output):
    with open(env["COUNT"], "a") as count:
        print("fast", file=count)
    return {answer}
""")
        return dict(CI_FAST=str(folder))

    def test_fast_servers_only_confirm(self):
        fast = self.fast()
        for expected in (["fast"], []):
            result = self.bend(self.folder(), **fast)
            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, "ALL PROOFS CHECK\n", ""))
            self.assertEqual(self.runs, expected)
        # Neither the official tools nor other servers read these verdicts.
        for env, expected in (({}, ["bend", "kernel"]), (self.fast("0, servers.VERDICT, b'' or b''"), [])):
            self.bend(self.folder(), **env)
            self.assertEqual(self.runs, expected)
        self.assertEqual(len(list(self.new.iterdir())), 3)

    def test_other_servers_have_other_keys(self):
        self.bend(self.folder(), **self.fast())
        self.bend(self.folder(), **self.fast("0, servers.VERDICT, b'' or b''"))
        self.assertEqual(self.runs, ["fast"])

    def test_official_tools_decide_the_rest(self):
        for answer in ("None", "1 / 0 if False else open('/missing')", "{}['x']"):
            fast = self.fast(answer)
            folder = self.folder(Verify=f"import Base\nwrong {self.serial}\n")
            result = self.bend(folder, **fast)
            self.assertEqual((result.returncode, self.runs), (1, ["fast", "bend"]))
            self.assertEqual(result.stderr, f"Location: --> {folder}/Verify.bend\n")
        self.assertIn("KeyError", (Path(fast["CI_FAST"]) / "errors.log").read_text())

    def test_official_bend_asks_the_official_kernel(self):
        # Bend starts the kernel's launcher itself. A fast answer there would
        # be recorded as the verdict of the official tools.
        fast = self.fast("(0, servers.VERDICT, b'') if kind == 'bendtt' else None")
        for args, asked in (((), ["fast"]), (("./Verify.bend", "--verdict"), [])):
            result = self.bend(self.folder(Verify=f"import Base\n# reject {len(args)}\n"), *args, **fast)
            self.assertEqual((result.returncode, self.runs), (1, [*asked, "bend", "kernel"]))

    def test_only_the_fast_servers(self):
        # Gooxedo tries this before it reserves memory for the official tools.
        fast = self.fast("None") | dict(CI_FAST_ONLY="1")
        for text, args in (("", ()), ("x = import ./Model.bend as M\n", ()), ("", ("Verify.bend",))):
            result = self.bend(self.folder(Verify="import Base\n" + text), *args, **fast)
            self.assertEqual((result.returncode, result.stdout, result.stderr), (memo.UNSETTLED, "", ""))
            self.assertNotIn("bend", self.runs)

    def test_changed_tools_miss(self):
        self.bend(self.folder())
        other = self.root / "other"
        for path, text in (("bend/bin/bend", BEND + "\n"), ("bendtt", KERNEL), ("bend/bend2/base.bend", "base")):
            (other / path).parent.mkdir(parents=True, exist_ok=True)
            (other / path).write_text(text)
            (other / path).chmod(0o700)
        memo.install(other)
        self.bend(self.folder(), PATH=f"{other}/bend/bin:{os.environ['PATH']}", BENDTT=str(other / "bendtt"))
        # The unchanged kernel still recognizes the same book.
        self.assertEqual(self.runs, ["bend"])

    def test_rejections_name_the_current_folder(self):
        for _ in range(2):
            folder = self.folder(Verify="import Base\nwrong\n")
            result = self.bend(folder)
            self.assertEqual(result.returncode, 1)
            self.assertEqual(result.stderr, f"Location: --> {folder}/Verify.bend\n")
        self.assertEqual(self.runs, [])

    def test_crashes_and_kills_are_not_recorded(self):
        for text, env in (("crash", {}), ("overflow", {}), ("fine", dict(KILL="1"))):
            for _ in range(2):
                result = self.bend(self.folder(Verify=f"import Base\n{text}\n"), **env)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(self.runs, ["bend"])
        self.assertFalse(list(self.new.iterdir()))

    def test_unclosed_or_foreign_inputs_always_run(self):
        for text in ("import ./Missing.bend as M\n", 'def e() -> X:\n  import "./e.c"\n', "import p@1/main.bend as P\n",
                     "x = import ./Model.bend as M\n"):
            for _ in range(2):
                self.bend(self.folder(Verify=text))
                self.assertIn("bend", self.runs)
        for args in (["Verify.bend"], ["Verify.bend", "-o", "out.js"], ["./Verify.bend", "--verdict"]):
            for _ in range(2):
                self.bend(self.folder(), *args)
                self.assertIn("bend", self.runs)

    def test_links_and_outside_files_always_run(self):
        # Bend follows real paths, where the neighbours can be different.
        library = self.folder()
        for link, target in (("Model.bend", library / "Model.bend"), ("LAWS.bend", library / "Model.bend")):
            for _ in range(2):
                folder = self.folder()
                (folder / link).unlink(missing_ok=True)
                (folder / link).symlink_to(target)
                self.bend(folder)
                self.assertIn("bend", self.runs)
        linked = self.root / "linked"
        linked.symlink_to(library)
        nested = self.folder(Verify=f"import ../{library.name}/Model.bend as M\n")
        for _ in range(2):
            self.bend(nested)
            self.assertIn("bend", self.runs)
        for _ in range(2):
            self.bend(self.folder(), BUN_OPTIONS="--preload ./x.js")
            self.assertIn("bend", self.runs)

    def test_exported_book(self):
        for expected in (["bend"], []):
            folder = self.folder()
            self.assertEqual(self.bend(folder, "Verify.bend", "-o", "Proof.bendtt").returncode, 0)
            self.assertEqual(self.runs, expected)
            self.assertTrue((folder / "Proof.bendtt").read_text().startswith("book import Base"))
        # Mutation checks export repeatedly to the same name.
        (folder / "Verify.bend").write_text("import Base\nother\n")
        for expected in (["bend"], []):
            self.bend(folder, "Verify.bend", "-o", "Proof.bendtt")
            self.assertEqual(self.runs, expected)
            self.assertEqual((folder / "Proof.bendtt").read_text(), "book import Base\nother\n")

    def test_recording_adapter(self):
        # Gooxedo archives the exact book through trusted/record.py.
        kernel = self.temp / "bendtt"
        books = []
        for expected in (["bend", "kernel"], []):
            folder = self.folder()
            book = folder / "Proof.bendtt"
            result = self.bend(folder, BENDTT=str(ROOT / "trusted/record.py"), GOOXEDO_KERNEL=str(kernel),
                               GOOXEDO_PROOF=str(book))
            self.assertEqual((result.returncode, self.runs), (0, expected), result.stderr)
            books.append(book.read_bytes())
        self.assertEqual(*books)
        # An existing archive has to reach the adapter, which refuses it.
        result = self.bend(folder, BENDTT=str(ROOT / "trusted/record.py"), GOOXEDO_KERNEL=str(kernel),
                           GOOXEDO_PROOF=str(book))
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.runs, ["bend"])

    def test_large_proofs(self):
        # Bend then only saves the book. Gooxedo has to run the kernel itself,
        # also when it reuses a record of Bend.
        elaborate = runpy.run_path(str(ROOT / "gooxedo"))["elaborate"]
        kernel = self.temp / "bendtt"

        def check(text, limit):
            folder = self.folder(PROOF="import Base\n", Verify=f"import Base\n{text}\n")
            self.count.write_text("")
            with patch.dict(os.environ, self.env, clear=True), patch.dict(elaborate.__globals__, LARGE_PROOF=limit):
                try:
                    elaborate(folder, "bend", kernel, folder / "Proof.bendtt", True, None, None, "example")
                    accepted = True
                except ValueError:
                    accepted = False
            return accepted, self.count.read_text().split()

        self.assertEqual(check("# fine", 0), (True, ["bend", "kernel"]))
        self.assertEqual(check("# fine", 0), (True, []))
        self.assertEqual(check("# reject", 0), (False, ["bend", "kernel"]))
        self.assertEqual(check("# reject", 0), (False, []))
        self.assertEqual(check("# reject crash", 0), (False, ["bend"]))
        # The usual order never takes the saved answer as a verdict.
        self.assertFalse(check("# reject", 10**9)[0])
        for adapter, runs in (("record_later", ["bend"]), ("record", ["bend", "kernel"])):
            folder = self.folder()
            self.bend(folder, BENDTT=str(ROOT / f"trusted/{adapter}.py"), GOOXEDO_KERNEL=str(kernel),
                      GOOXEDO_PROOF=str(folder / "Proof.bendtt"))
            self.assertEqual(self.runs, runs)

    def test_set_live_defers_the_kernel(self):
        # Exercise the actual script size and keep the kernel verdict.
        # The recording adapter alone would accept the rejection.
        cli = runpy.run_path(str(ROOT / "gooxedo"))
        memory = cli["memory"]
        kernel = self.temp / "bendtt"
        source = ROOT / "examples/lifetimes/set-live"
        folder = self.folder(PROOF=(source / "PROOF.bend").read_text(),
                             BACKEND=(source / "BACKEND.bend").read_text(),
                             Verify="import Base\n# reject\n")
        with patch.dict(os.environ, self.env, clear=True), patch.object(memory, "run", wraps=memory.run) as run:
            with self.assertRaisesRegex(ValueError, "BendTT rejected"):
                cli["elaborate"](folder, "bend", kernel, folder / "Proof.bendtt",
                                 False, folder, None, "life_set_live (root 243422)")
        self.assertEqual(Path(run.call_args.kwargs["env"]["BENDTT"]), ROOT / "trusted/record_later.py")
        self.assertEqual(self.count.read_text().split(), ["bend", "kernel"])

    def test_small_scripts_with_large_process_trees_still_require_the_kernel(self):
        cli = runpy.run_path(str(ROOT / "gooxedo"))
        memory, kernel = cli["memory"], self.temp / "bendtt"
        for name in ("cg_emit_in_span", "node_extra_index"):
            with self.subTest(name=name), patch.dict(os.environ, self.env, clear=True), \
                    patch.object(memory, "run", wraps=memory.run) as run:
                # A reused elaboration must still go through the kernel verdict.
                for expected in (["bend", "kernel"], []):
                    self.count.write_text("")
                    folder = self.folder(PROOF="import Base\n", Verify=f"import Base\n# reject {name}\n")
                    book = folder / "Proof.bendtt"
                    with self.assertRaisesRegex(ValueError, "BendTT rejected"):
                        cli["elaborate"](folder, "bend", kernel, book, False, folder, None, f"{name} (root 1)")
                    self.assertEqual(Path(run.call_args.kwargs["env"]["BENDTT"]), ROOT / "trusted/record_later.py")
                    self.assertEqual(self.count.read_text().split(), expected)
                    self.assertFalse(book.exists())

    def test_kernel_rejection(self):
        book = self.root / "changed.bendtt"
        for text, runs in (("reject", []), ("reject crash", ["kernel"])):
            book.write_text(text)
            for expected in (["kernel"], runs):
                self.count.write_text("")
                result = subprocess.run([self.temp / "bendtt", book], env=self.env, capture_output=True, text=True)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(self.count.read_text().split(), expected)

    def test_damaged_record_runs_again(self):
        self.bend(self.folder())
        for path in self.new.iterdir():
            path.write_bytes(path.read_bytes()[:-3])
        self.assertEqual(self.bend(self.folder()).returncode, 0)
        self.assertEqual(self.runs, ["bend", "kernel"])

    def test_failed_job_keeps_no_rejections(self):
        self.bend(self.folder())
        self.bend(self.folder(Verify="import Base\nwrong\n"))
        delta = self.root / "delta"
        self.assertEqual(memo.select(self.new, delta, True), 2)
        self.assertTrue(all(json.loads(p.read_bytes().partition(b"\n")[0])["code"] == 0 for p in delta.iterdir()))
        self.assertEqual(memo.select(self.new, delta, False), 1)
        self.assertEqual(memo.merge([delta], self.store), 3)
        self.assertEqual(memo.merge([delta], self.store), 0)
        for path in self.new.iterdir():
            path.unlink()
        self.assertEqual(self.bend(self.folder()).returncode, 0)
        self.assertEqual(self.runs, [])

    def test_records_are_bound_to_key_and_code(self):
        self.bend(self.folder(Verify="import Base\nwrong\n"))
        path, = self.new.iterdir()
        data = path.read_bytes()
        source = self.root / "forged"
        source.mkdir()
        for name, forged in ((path.name, data.replace(b'"code": 1', b'"code": 0')), ("0" * 64, data)):
            (source / name).write_bytes(forged)
            with self.assertRaises(ValueError):
                memo.merge([source], self.store)
            (source / name).unlink()
        path.write_bytes(data.replace(b'"code": 1', b'"code": 0'))
        self.assertEqual(self.bend(self.folder(Verify="import Base\nwrong\n")).returncode, 1)
        self.assertEqual(self.runs, ["bend"])

    def test_main_is_offered_only_records_this_run_used(self):
        delta, log, output = self.root / "delta", self.root / "log", self.root / "offer"
        delta.mkdir()
        for name in ("mine", "unused"):
            (delta / name).touch()
        log.write_text("bend mine\nbend elsewhere\n")
        self.assertEqual(memo.offer(delta, log, output), 1)
        self.assertEqual(sorted(p.name for p in output.iterdir()), ["mine", "used"])
        self.assertEqual((output / "used").read_text(), "elsewhere\n")

    def test_an_example_shard_gets_what_its_compiler_shard_read_from_main(self):
        folder, output = self.root / "memo", self.root / "output"
        for name in ("new", "store", "delta"):
            (folder / name).mkdir(parents=True)
        old, new, unused = (f"{number:064x}" for number in (1, 2, 3))
        for name, key in (("store", old), ("store", unused), ("new", new)):
            (folder / name / key).write_bytes(memo.pack(key, 0, b"", b"", None, self.root))
        (folder / "log").write_text(f"bend {old}\nbend {new}\n")
        with patch.dict(os.environ, GITHUB_OUTPUT=str(output)):
            memo.main("select", folder, "success")
        self.assertEqual(sorted(p.name for p in (folder / "offer").iterdir()), [new, "used"])
        self.assertEqual([p.name for p in (folder / "shared").iterdir()], [old])
        # The example shard downloads both artifacts into one folder.
        self.assertEqual(memo.merge([folder / "offer", folder / "shared"], self.root / "examples"), 2)

    def test_main_keeps_the_records_used_last_in_each_group(self):
        groups = {"compiler-3": "compiler", "compiler": "compiler", "Compiler": "compiler", "regression-examples-12": "examples",
                  "regression-core": "regression", "regression": "regression"}
        self.assertEqual({job: memo.group(job) for job in groups}, groups)
        self.assertEqual(set(groups.values()), set(memo.GROUPS))
        main, incoming = self.root / "main", self.root / "incoming"

        def records(job, *numbers, used=()):
            shutil.rmtree(incoming, ignore_errors=True)
            folder = incoming / f"memo-{job}"
            folder.mkdir(parents=True)
            for number in numbers:
                key = f"{number:064x}"
                (folder / key).write_bytes(memo.pack(key, 0, b"", b"", None, self.root))
            (folder / "used").write_text("".join(f"{number:064x}\n" for number in used))

        def kept(name):
            return sorted(int(path.name, 16) for path in (main / name).iterdir())

        records("compiler-1", 1, 2, 3)
        size = (incoming / "memo-compiler-1" / f"{1:064x}").stat().st_size
        limits = dict.fromkeys(memo.GROUPS, 3 * size)
        self.assertEqual(memo.keep(incoming, main, limits), ["compiler"])
        for age, number in enumerate((3, 2, 1)):
            os.utime(main / "compiler" / f"{number:064x}", (1000 - age, 1000 - age))
        # Number 1 was unused for longest, but this run read it from main. The
        # nightly run has removed number 9, which must not come back.
        records("compiler-2", 4, used=(1, 9))
        self.assertEqual(memo.keep(incoming, main, limits), ["compiler"])
        self.assertEqual(kept("compiler"), [1, 3, 4])
        self.assertEqual((kept("examples"), kept("regression")), ([], []))
        records("regression-examples-1", 5)
        self.assertEqual(memo.keep(incoming, main, limits), ["examples"])
        self.assertEqual((kept("compiler"), kept("examples")), ([1, 3, 4], [5]))
        records("compiler-2", 4)
        self.assertEqual(memo.keep(incoming, main, limits), [])
        (incoming / f"{6:064x}").touch()
        with self.assertRaises(ValueError):
            memo.keep(incoming, main, limits)

    def test_merge_rejects_unexpected_files(self):
        for name, data in (("notes", b"x"), ("0" * 64, b"x")):
            source = self.root / f"source-{name[:3]}"
            source.mkdir()
            (source / name).write_bytes(data)
            with self.assertRaises(ValueError):
                memo.merge([source], self.store)


if __name__ == "__main__":
    unittest.main()
