"""Compare the servers of tools/ci_fast.py with the official Bend and BendTT.

It needs those, so it runs where the pinned tools are installed. For the
checker, the short books below state for each rule one definition that must pass and some
that must not. Then many random changes of the good ones follow. The fast
checker may refuse more than the kernel, which costs only time, but may never
accept a book that the kernel refuses.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ci_fast, ci_memo
CHANGES = int(os.environ.get("CHANGED_BOOKS", "600"))

# Terms are written as Bend writes them. Later definitions may be named by
# earlier ones, as in its own books.
LIBRARY = """
Empty : *(.Q2) = <>

Bool.arms : ∀x0 : <False, True> -> *(.Q2) = λ{.False: <()>; λ{.True: <()>; λ{}}}

Bool : *(.Q2) = Σx0 : <False, True> -> (Bool.arms x0)

Nat.arms : ∀x0 : <Zero, Succ> -> *(.Q2) = λ{.Zero: <()>; λ{.Succ: Σx0 : Nat -> <()>; λ{}}}

Nat : *(.Q2) = Σx0 : <Zero, Succ> -> (Nat.arms x0)

one : Nat = (.Succ, ((.Zero, ()), ()))

two : Nat = (.Succ, (one, ()))

Nat.add : ∀x0 : Nat -> ∀x1 : Nat -> Nat = λ{(,): λ{.Zero: λ{(): λx0 => x0; λ{}}; λ{.Succ: λ{(,): λx0 => λ{(): λx1 => (.Succ, ((Nat.add x0 x1), ())); λ{}}}; λ{}}}}
"""

GOOD = {
    "a number": "t : Nat = (.Succ, ((.Zero, ()), ()))",
    "a case for each label": "t : ∀x0 : Bool -> Nat = λ{(,): λ{.False: λ{(): one; λ{}}; λ{.True: λ{(): two; λ{}}; λ{}}}}",
    "computed equality": "t : {(Nat.add one one) == two : Nat} = {==}",
    "equality under a binder": "t : {λx0 => (Nat.add one x0) == λx0 => (.Succ, (x0, ())) : ∀x0 : Nat -> Nat} = {==}",
    "one use": "t : ∀x0 : Nat -> Nat = λx0 => x0",
    "many uses of a shared argument": "t : ∀+x0 : Nat -> Nat = λ+x0 => (Nat.add x0 x0)",
    "an erased argument": "t : ∀-x0 : Nat -> Nat = λ-x0 => one",
    "a use in a type": "t : ∀-x0 : Nat -> {x0 == x0 : Nat} = λ-x0 => {==}",
    "descent through a field": "t : ∀x0 : Nat -> Nat = λ{(,): λ{.Zero: λ{(): one; λ{}}; λ{.Succ: λ{(,): λx0 => λ{(): (t x0); λ{}}}; λ{}}}}",
    "no cases of nothing": "t : ∀x0 : Empty -> Nat = λ{}",
    "a type that names a later definition": "t : (u one) = one\n\nu : ∀x0 : Nat -> *(.Q2) = λx0 => Nat",
    "an opaque definition used by name": "opaque u : Nat = one\n\nt : {u == u : Nat} = {==}",
    "a type of any quantity": "t : ∀-x0 : <Q0, Q1, Q2> -> ∀-x1 : *(x0) -> *(x0) = λ-x0 => λ-x1 => Σx2 : x1 -> <()>",
    "a rewrite": "t : ∀-x0 : Nat -> ∀-x1 : Nat -> ∀x2 : {x0 == x1 : Nat} -> {x1 == x0 : Nat} = "
                 "λ-x0 => λ-x1 => λx2 => %x2 : x3, x4 => {x3 == x0 : Nat}; {==}",
}

BAD = {
    "an unknown label": "t : Bool = (.Maybe, ())",
    "a wrong payload": "t : Nat = (.Zero, one)",
    "a missing case": "t : ∀x0 : Bool -> Nat = λ{(,): λ{.False: λ{(): one; λ{}}; λ{}}}",
    "a case twice": "t : ∀x0 : Bool -> Nat = λ{(,): λ{.False: λ{(): one; λ{}}; λ{.False: λ{(): two; λ{}}; λ{.True: λ{(): two; λ{}}; λ{}}}}}",
    "a case with another type": "t : ∀x0 : Bool -> Nat = λ{(,): λ{.False: λ{(): one; λ{}}; λ{.True: λ{(): Nat; λ{}}; λ{}}}}",
    "a false equation": "t : {(Nat.add one one) == one : Nat} = {==}",
    "a false equation under a binder": "t : {λx0 => (Nat.add one x0) == λx0 => x0 : ∀x0 : Nat -> Nat} = {==}",
    "stuck terms that only look alike": "t : {λ+x0 => λ+x1 => (Nat.add x0 x1) == λ+x0 => λ+x1 => (Nat.add x1 x0) : ∀+x0 : Nat -> ∀+x1 : Nat -> Nat} = {==}",
    "a value that uses a later definition": "t : Nat = u\n\nu : Nat = one",
    "a rewrite that gives another type": "t : ∀-x0 : Nat -> ∀-x1 : Nat -> ∀x2 : {x0 == x1 : Nat} -> {x1 == x0 : Nat} = "
                                         "λ-x0 => λ-x1 => λx2 => %x2 : x3, x4 => {x0 == x0 : Nat}; {==}",
    "a rewrite with a false start": "t : ∀-x0 : Nat -> ∀-x1 : Nat -> ∀x2 : {x0 == x1 : Nat} -> {x1 == x0 : Nat} = "
                                    "λ-x0 => λ-x1 => λx2 => %x2 : x3, x4 => {x1 == x3 : Nat}; {==}",
    "a rewrite by something else": "t : ∀x0 : Nat -> {x0 == one : Nat} = λx0 => %x0 : x1, x2 => {x1 == x1 : Nat}; {==}",
    "two uses of one": "t : ∀x0 : Nat -> Nat = λx0 => (Nat.add x0 x0)",
    "a live use of an erased argument": "t : ∀-x0 : Nat -> Nat = λ-x0 => x0",
    "cases of an erased argument": "t : ∀-x0 : Empty -> Nat = λ{}",
    "an erased argument passed as live": "t : ∀-x0 : Nat -> Nat = λ-x0 => (Nat.add x0 one)",
    "another quantity than its binder": "t : Nat = (Nat.add -one one)",
    "no descent": "t : ∀x0 : Nat -> Nat = λx0 => (t x0)",
    "a larger argument": "t : ∀x0 : Nat -> Nat = λx0 => (t (.Succ, (x0, ())))",
    "itself": "t : Empty = t",
    "each other": "t : ∀x0 : Nat -> Empty = λx0 => (u x0)\n\nu : ∀x0 : Nat -> Empty = λx0 => (t x0)",
    "an unknown name": "t : Nat = missing",
    "a name twice": "t : Nat = one\n\nt : Nat = two",
    "an unbound variable": "t : Nat = x0",
    "a type in place of a value": "t : Nat = Nat",
    "a value in place of a type": "t : one = one",
    "a function that isn't one": "t : Nat = (one one)",
    "an inhabitant of nothing": "t : Empty = ()",
    "a wrong type of the same shape": "t : Bool = (.Succ, ((.Zero, ()), ()))",
}

WORD = re.compile(r"\(,\)|\(\)|=>|->|==|[∀Σλ]|\.?[A-Za-z0-9_][A-Za-z0-9_.]*|\s+|\S")


def book(text):
    return f"{LIBRARY.strip()}\n\n{text}\n"


def change(text, choose):
    """Change one place, and keep the text readable more often than not."""
    words = WORD.findall(text)
    names = [i for i, word in enumerate(words) if re.match(r"\.?[A-Za-z0-9_]", word)]
    kind = choose.choice(("name", "name", "swap", "drop", "quantity", "library"))
    at = choose.choice(names)
    if kind == "name":
        words[at] = words[choose.choice(names)]
    elif kind == "swap":
        other = choose.choice(names)
        words[at], words[other] = words[other], words[at]
    elif kind == "drop":
        words[at] = choose.choice((".Zero", ".Succ", ".True", ".False", "()", "Nat", "x0", "x1"))
    elif kind == "library":
        words[at] = choose.choice(("one", "two", "Empty", "Bool", "Nat.add", "t", "{==}", "λ{}", "(.Zero, ())"))
    else:
        binders = [i for i, word in enumerate(words) if word in "∀λ" and i + 1 < len(words)]
        if binders:
            at = choose.choice(binders) + 1
            words[at] = choose.choice(("+", "-")) + words[at] if words[at] not in "+-" else ""
    return "".join(words)


def real(path):
    """The tool behind a launcher of tools/ci_memo.py."""
    path = Path(path).resolve()
    behind = path.with_name(f"{path.name}.real")
    return behind if behind.is_file() else path


class FastChecker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.folder = Path(temp.name)
        cls.kernel = real(os.environ["BENDTT"])
        cls.checker = cls.folder / "checker"
        compiler = os.environ.get("CC", "clang-18").replace("clang", "clang++")
        subprocess.run([compiler, "-std=c++17", "-O2", ROOT / "tools/fast/checker.cpp", "-o", cls.checker, "-lpthread"], check=True)

    def official(self, path):
        result = subprocess.run([self.kernel, path], capture_output=True, text=True)
        self.assertGreaterEqual(result.returncode, 0, path.read_text())
        return result.returncode == 0 and result.stdout == "ALL PROOFS CHECK\n"

    def judge(self, texts):
        """Ask the kernel about each book alone, and one checker about all of them in turn."""
        paths = []
        for text in texts:
            paths.append(self.folder / f"{self.id()}-{len(paths)}.bendtt")
            paths[-1].write_text(text)
        with ThreadPoolExecutor(4) as pool:
            official = list(pool.map(self.official, paths))
        output = subprocess.run([self.checker, *paths], capture_output=True).stdout.decode(errors="replace")
        # A complaint about the text can quote several lines of it.
        lines = [line for line in output.splitlines() if line.startswith(f"{self.folder}/")]
        self.assertEqual(len(lines), len(paths))
        fast = [line.removeprefix(f"{path} ").split()[0] for line, path in zip(lines, paths, strict=True)]
        return list(zip(official, fast, strict=True))

    def test_each_rule(self):
        found = self.judge([book(text) for text in (*GOOD.values(), *BAD.values())])
        wanted = [(True, "ok")] * len(GOOD) + [(False, "no")] * len(BAD)
        for name, got, want in zip((*GOOD, *BAD), found, wanted, strict=True):
            with self.subTest(name):
                self.assertEqual(got, want)

    def test_a_name_with_another_meaning(self):
        # The checker keeps what it learned, so each book follows one in which
        # the same text was true.
        true = "t : {(f one) == two : Nat} = {==}"
        texts = [f"f : ∀x0 : Nat -> Nat = {f}\n\n{true}" for f in
                 ("λx0 => (.Succ, (x0, ()))", "λx0 => x0", "λx0 => (Nat.add one x0)", "λx0 => (f x0)")]
        texts += [f"opaque {texts[0]}", texts[0], f"{true}\n\nf : ∀x0 : Nat -> Nat = λx0 => one"]
        self.assertEqual(self.judge([book(text) for text in texts]),
                         [(True, "ok"), (False, "no"), (True, "ok"), (False, "no"), (False, "no"), (True, "ok"), (False, "no")])

    def test_nothing_is_not_accepted(self):
        for path, text in (("empty", ""), ("spaces", "\n\n\n"), ("cut", book("t : Nat =")), ("bytes", "\0\n\n\0"),
                           ("not-a-text", book(GOOD["a number"]) + "# \udcff\n"),
                           ("endless", book("t : ∀x0 : Nat -> *(.Q2) = λx0 => (t {one : (t one)})"))):
            (self.folder / path).write_text(text, errors="surrogateescape")
            result = subprocess.run([self.checker, self.folder / path], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stdout)
        self.assertEqual(subprocess.run([self.checker, self.folder / "missing"], capture_output=True).returncode, 1)

    def test_changed_books(self):
        choose = random.Random(20261231)
        library = book("").strip().split("\n\n")
        texts = []
        for _ in range(CHANGES):
            if choose.random() < 0.3:
                changed = library.copy()
                at = choose.randrange(len(changed))
                changed[at] = change(changed[at], choose)
                texts.append("\n\n".join((*changed, choose.choice([*GOOD.values()]))) + "\n")
            else:
                texts.append(book(change(choose.choice([*GOOD.values()]), choose)))
        found = self.judge(texts)
        for text, (official, fast) in zip(texts, found, strict=True):
            self.assertFalse(fast == "ok" and not official, text)
        counts = Counter(found)
        # Nearly every good one passes in both, or the comparison shows little.
        self.assertGreater(counts[True, "ok"], CHANGES // 10, counts)
        self.assertLessEqual(counts[True, "no"] + counts[True, "unsure"], CHANGES // 100, counts)
        print(f"{CHANGES} changed books: {counts[True, 'ok']} pass and {counts[False, 'no']} fail in both", file=sys.stderr)


SHARED = """import Base

def double(n: Nat) -> Nat:
  match n:
    case Zero{}:
      Zero{}
    case Succ{less}:
      Succ{Succ{double(less)}}
"""
PROOF = """import Base
import ./Shared.bend as Shared

def four() -> {Shared.double(2n) == 4n : Nat}:
  {==}
"""


class FastServers(unittest.TestCase):
    """The whole way of a proof: launcher, client, patched Bend and checker."""

    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.folder = Path(temp.name).resolve()
        cls.tools = cls.folder / "tools"
        bend = real(shutil.which("bend"))
        shutil.copytree(bend.parents[1] / "bend2", cls.tools / "bend/bend2")
        (cls.tools / "bend/bin").mkdir()
        shutil.copy(bend, cls.tools / "bend/bin/bend")
        shutil.copy(real(os.environ["BENDTT"]), cls.tools / "bendtt")
        ci_memo.install(cls.tools)
        cls.fast = ci_fast.build(cls.tools)
        cls.addClassCleanup(ci_fast.stop, cls.fast)
        cls.new = cls.folder / "new"
        cls.new.mkdir()
        cls.serial = 0

    def bend(self, *args, only=True, **files):
        """Run the launcher in a new folder, with only the fast tools, both or only the official ones."""
        type(self).serial += 1
        self.cwd = self.folder / f"case{self.serial}"
        self.cwd.mkdir()
        for name, text in (dict(Verify=PROOF, Shared=SHARED) | files).items():
            (self.cwd / f"{name}.bend").write_text(text)
        env = {name: value for name, value in os.environ.items() if not name.startswith(("BUN_", "BEND_", "CI_"))}
        env |= dict(BENDTT=str(self.tools / "bendtt"), CI_FAST=str(self.fast), CI_MEMO_NEW=str(self.new),
                    CI_MEMO_REUSE="false", BEND_NO_TELEMETRY="1")
        if only:
            env["CI_FAST_ONLY"] = "1"
        elif only is None:
            del env["CI_FAST"]
        return subprocess.run([self.tools / "bend/bin/bend", *(args or ("Verify.bend", "--verdict"))], cwd=self.cwd,
                              env=env, capture_output=True, text=True)

    def test_a_proof_and_its_book(self):
        fast = self.bend()
        self.assertEqual((fast.returncode, fast.stdout, fast.stderr), (0, "ALL PROOFS CHECK\n", ""))
        self.assertEqual(self.bend("Verify.bend", "-o", "Proof.bendtt").returncode, 0)
        fast = (self.cwd / "Proof.bendtt").read_bytes()
        official = self.bend("Verify.bend", "-o", "Proof.bendtt", only=None)
        self.assertEqual((official.returncode, official.stderr), (0, ""))
        self.assertEqual((self.cwd / "Proof.bendtt").read_bytes(), fast)

    def test_numbers_that_the_server_keeps(self):
        text = PROOF + "".join(f"\ndef n{i}() -> {{{n}n == {n}n : Nat}}:\n  {{==}}\n" for i, n in enumerate((0, 1, 255, 1023, 1024, 1023, 5000)))
        books = []
        for only in (True, True, None):
            self.assertEqual(self.bend("Verify.bend", "-o", "Proof.bendtt", only=only, Verify=text).returncode, 0)
            books.append((self.cwd / "Proof.bendtt").read_bytes())
        self.assertEqual(books[0], books[2])
        self.assertEqual(books[1], books[2])

    def test_a_shared_file_that_changed(self):
        # The server keeps the first one. Both have the same length and name.
        self.assertEqual(self.bend().returncode, 0)
        other = SHARED.replace("Succ{Succ{double(less)}}", "Succ{Zero{}}            ")
        self.assertEqual(self.bend(Shared=other).returncode, ci_memo.UNSETTLED)
        self.assertEqual(self.bend().returncode, 0)

    def test_mistakes_reach_the_official_tools(self):
        mistakes = dict(
            false=PROOF.replace("4n", "5n"),
            hole=PROOF.replace("{==}\n", "?rest\n"),
            unknown=PROOF.replace("Shared.double", "Shared.triple"),
            mistyped=PROOF.replace(": Nat}", ": Bool}"),
            endless=PROOF.replace("import ./", "def loop(n: Nat) -> Empty:\n  loop(n)\nimport ./"),
            unfinished=PROOF + "\nlaw five:\n  {Shared.double(2n) == 5n : Nat}\n",
            unreadable="law (",
        )
        for name, text in mistakes.items():
            with self.subTest(name):
                self.assertEqual(self.bend(Verify=text).returncode, ci_memo.UNSETTLED)
                refused = self.bend(Verify=text, only=False)
                self.assertEqual(refused.returncode, 1, refused.stdout)
                self.assertNotIn("ALL PROOFS CHECK", refused.stdout)

    def test_refusals_for_tests(self):
        # Tests that break a proof ask where it fails. Only a wrong type counts.
        path = self.folder / "refused.bendtt"
        wanted = {GOOD["computed equality"]: None, BAD["a false equation"]: "t", BAD["a case with another type"]: "t",
                  # BendTT names `other`, the first in the book, and the checker starts with `lemma`.
                  "early : {lemma == lemma : {one == two : Nat}} = {==}\n\nother : {two == one : Nat} = {==}\n\n"
                  "lemma : {one == two : Nat} = {==}": "other",
                  BAD["two uses of one"]: None, BAD["a name twice"]: None, "t : Nat =": None}
        for text, name in wanted.items():
            path.write_text(book(text))
            with patch.dict(os.environ, CI_FAST=str(self.fast)):
                self.assertIn(ci_fast.refusal(path), {name, None if name == "other" else name}, text)
            official = subprocess.run([real(os.environ["BENDTT"]), path], capture_output=True, text=True).stdout
            self.assertEqual("\nexpected: " in official and "\nobserved: " in official, name is not None, text)
            self.assertTrue(name is None or f"In {name}:" in official, official)
            # The nightly run has no fast servers, so the kernel has to answer.
            with patch.dict(os.environ, CI_FAST=""):
                self.assertIsNone(ci_fast.refusal(path))

    def test_a_server_that_ends(self):
        self.assertEqual(self.bend().returncode, 0)
        ci_fast.stop(self.fast)
        self.assertEqual(self.bend().returncode, 0)

    def test_another_adapter(self):
        # A test that puts its own program in the kernel's place needs it to run.
        adapter = self.folder / "adapter"
        adapter.write_text("#!/bin/sh\nexit 1\n")
        adapter.chmod(0o700)
        with self.assertRaises(KeyError):
            ci_fast.settle(self.fast, "bend", ["Verify.bend", "--verdict"], self.folder, dict(BENDTT=str(adapter)), "book")
        environment = dict(BENDTT=str(adapter), GOOXEDO_KERNEL=str(self.tools / "bendtt"))
        self.assertIsNone(ci_fast.settle(self.fast, "bend", ["Verify.bend", "--verdict"], self.folder, environment, "book"))
        self.assertIsNone(ci_fast.settle(self.fast, "bend", ["Verify.bend", "--verdict"], self.folder,
                                         dict(BENDTT=str(adapter)), None))


if __name__ == "__main__":
    unittest.main()
