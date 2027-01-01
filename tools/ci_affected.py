"""Find the checks that a change in tests/ can affect.

Each check of CI starts at a few functions of tests/check.py or at some
files in tests/. From there this follows imports, file names in the text, and
the functions that a function of check.py names. Everything found counts as
an input. It may find too much. A shard that reads a file unknown to all its
checks fails (`watch` below), so most gaps show when they are made.
"""

import ast
from contextlib import contextmanager
from fnmatch import fnmatchcase
from functools import cached_property, lru_cache
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECK = "tests/check.py"
RUNTIME = "compiler_runtime"
EXAMPLES, CASES = "compiler_examples", "COMPILER_CASES"
MAIN = "__main__"
EXAMPLE = "example "
# What the jobs run besides tests/check.py.
COMPILER = ("tests/compiler.py", "tests/specializations.py", "tests/events.mjs") # The last by `gooxedo`.
COMMANDS = {
    "regression-interfaces": ("tests/extractors.py", "tests/fixed_writers.py"),
    "regression-machine": ("tests/flat_memory.py", "tests/bounds.py", "tests/byte_machine.py"),
}


def literal(node, name, value):
    """What a condition on the function's name is, or None if this can't tell."""
    if isinstance(node, ast.BoolOp):
        parts = [literal(part, name, value) for part in node.values]
        stop = isinstance(node.op, ast.Or)
        return stop if stop in parts else None if None in parts else not stop
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        inner = literal(node.operand, name, value)
        return None if inner is None else not inner
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "startswith"
            and isinstance(node.func.value, ast.Name) and node.func.value.id == name
            and len(node.args) == 1 and isinstance(node.args[0], ast.Constant) and not node.keywords):
        return value.startswith(node.args[0].value)
    if (isinstance(node, ast.Compare) and len(node.ops) == 1 and isinstance(node.left, ast.Name)
            and node.left.id == name):
        if isinstance(node.ops[0], (ast.Is, ast.IsNot)):
            other = node.comparators[0]
            return isinstance(node.ops[0], ast.IsNot) if isinstance(other, ast.Constant) and other.value is None else None
        try:
            other = ast.literal_eval(node.comparators[0])
        except ValueError:
            return None
        if isinstance(node.ops[0], (ast.Eq, ast.NotEq)):
            return (value == other) == isinstance(node.ops[0], ast.Eq)
        if isinstance(node.ops[0], (ast.In, ast.NotIn)) and isinstance(other, (tuple, list, set)):
            return (value in other) == isinstance(node.ops[0], ast.In)
    return None


def branches(statements, name, value):
    """Only the statements that one function's check can run, without their other branches."""
    for node in statements:
        if not isinstance(node, ast.If):
            yield node
        elif (answer := literal(node.test, name, value)) is None:
            yield ast.Expr(node.test)
            yield from branches(node.body + node.orelse, name, value)
        else:
            yield from branches(node.body if answer else node.orelse, name, value)


def rows(statements, value):
    """Only one function's rows in the table of extra checks."""
    for node in statements:
        if not isinstance(node, ast.Assign) or not isinstance(node.value, ast.Tuple):
            yield node # Not the known form: then every row counts.
            continue
        for row in node.value.elts:
            if isinstance(row, ast.Tuple) and row.elts and isinstance(row.elts[0], ast.Constant):
                if row.elts[0].value == value:
                    yield ast.Expr(row)
            elif (isinstance(row, ast.Starred) and isinstance(row.value, ast.GeneratorExp) and len(row.value.generators) == 1
                  and isinstance(names := row.value.generators[0].iter, ast.Tuple)
                  and all(isinstance(name, ast.Constant) for name in names.elts)):
                if value in [name.value for name in names.elts]:
                    yield ast.Expr(ast.Tuple([row.value.elt, row.value.generators[0].target]))
            else:
                yield ast.Expr(row)


class Tests:
    """The files in tests/ of one tree and what each of them names."""

    def __init__(self, files, read):
        self.files, self.read = frozenset(files), read
        self.folders, self.names = {}, {}
        for path in self.files:
            self.names.setdefault(path.rpartition("/")[2], set()).add(path)
            for folder in Path(path).parents:
                if str(folder) not in ("tests", "."):
                    self.folders.setdefault(folder.name, set()).add(path)

    @lru_cache(None)
    def text(self, path):
        return self.read(path)

    def named(self, text):
        """Files whose name, or the name of whose folder, is in a text."""
        found = set()
        for word in set(re.findall(r"[\w.*-]+", text)):
            word = word.strip(".")
            found |= self.names.get(word, set())
            # A plain word like "record" is mostly something else.
            if word in self.folders and ("_" in word or re.search(rf"tests/{re.escape(word)}\b|\b{re.escape(word)}/", text)):
                found |= self.folders[word]
            # An f-string names a file up to some part, which is a star here.
            if "*" in word and len(word.rpartition(".")[0].replace("*", "")) > 2:
                found.update(path for name, paths in self.names.items() if fnmatchcase(name, word) for path in paths)
        return found

    def python(self, tree):
        """Files and functions of check.py that a piece of Python names."""
        found = set()
        for node in ast.walk(tree):
            modules = []
            if isinstance(node, ast.Import):
                modules = [alias.name for alias in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module:
                modules = [node.module]
                if node.module == "check":
                    found.update((CHECK, alias.name) for alias in node.names)
            elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "check":
                found.add((CHECK, node.attr))
            elif isinstance(node, ast.JoinedStr):
                found |= self.named("".join(part.value if isinstance(part, ast.Constant) else "*" for part in node.values))
            elif isinstance(node, ast.Constant) and isinstance(node.value, str):
                found |= self.named(node.value)
                # `compiler_driver` gets the name of a driver without its ending.
                found |= self.names.get(node.value + ".goose", set())
            for module in modules:
                module = module.removeprefix("tests.").split(".")[0]
                if (path := f"tests/{module}.py") in self.files:
                    found.add((CHECK, None) if path == CHECK else path)
        return found

    @lru_cache(None)
    def direct(self, path):
        text = self.text(path)
        own = self.folders.get(Path(path).stem, set())
        if path.endswith(".py"):
            # Many tests open the files of their own name by Path.with_suffix.
            own = own | {name for name in self.files if name.rpartition(".")[0] == path[:-3]}
            return self.python(ast.parse(text)) | own
        if path.endswith(".goose"):
            own = own.union(*(self.names.get(name + ".goose", ()) for name in re.findall(r"^\s*import\s+(\w+)", text, re.M)))
        return self.named(text) | own

    @cached_property
    def definitions(self):
        """The top-level parts of check.py by name. None has all the others."""
        found = {}
        for node in ast.parse(self.text(CHECK)).body:
            if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
                names = [node.name]
            elif isinstance(node, ast.Assign) and all(isinstance(target, ast.Name) for target in node.targets):
                names = [target.id for target in node.targets]
            elif isinstance(node, ast.If) and "__name__" in ast.unparse(node.test):
                names = [MAIN] # CI only imports it.
            else:
                names = [None]
            for name in names:
                found.setdefault(name, []).append(node)
        return found

    @lru_cache(None)
    def statement(self, node):
        """A statement of check.py as text, with the files and definitions it names."""
        names = {(CHECK, part.id) for part in ast.walk(node) if isinstance(part, ast.Name) and part.id in self.definitions}
        return ast.dump(node), frozenset(self.python(node) | names)

    @lru_cache(None)
    def part(self, name, root=None):
        nodes = self.definitions.get(name, [])
        # A test that depends on other things than the name keeps both branches,
        # and its place among the others doesn't matter.
        if root is not None and name == RUNTIME:
            function, = nodes
            nodes = branches(function.body, function.args.args[0].arg, root)
        elif root is not None and name == EXAMPLES:
            # CI always gives it a list of functions in `only`.
            function, = nodes
            nodes = [ast.Expr(function.args), *branches(function.body, "only", root)]
        elif root is not None and name == CASES:
            nodes = rows(nodes, root)
        found = [self.statement(node) for node in nodes]
        return [text for text, _ in found], frozenset().union(*(names for _, names in found))

    def inputs(self, files=(), functions=(), root=None):
        """Every input of a check, with its text: files, and parts of check.py."""
        found, pending = {}, [*files, *((CHECK, name) for name in (None, *functions))]
        while pending:
            item = pending.pop()
            if item in found:
                continue
            if isinstance(item, tuple):
                found[item], more = self.part(item[1], root if item[1] in (RUNTIME, EXAMPLES, CASES) else None)
            elif item == CHECK:
                # A file of check.py's name as data: then all of it counts.
                found[item], more = self.text(item), ()
            else:
                found[item], more = self.text(item) if item in self.files else "", self.direct(item) if item in self.files else ()
            pending.extend(more)
        return found


def checks(groups, names):
    """Where each check of CI starts: the files it runs and the functions of check.py."""
    result = {"compiler": dict(files=COMPILER)}
    result.update((shard, dict(functions=("configure", *functions))) for shard, functions in groups.items())
    result.update((shard, dict(files=files)) for shard, files in COMMANDS.items())
    for name in names:
        result[EXAMPLE + name] = dict(functions=("configure", EXAMPLES), root=name)
    return result


def plan():
    """The checks of this tree, from the regression plan that CI runs."""
    if (folder := str(ROOT / "tests")) not in sys.path:
        sys.path.insert(1, folder)
    import ci_regression # It imports this module.
    check = ci_regression.check
    groups = {shard: [fn.__name__ for fn in functions] for shard, functions in ci_regression.GROUPS.items()}
    names = [row["function"] for row in json.loads(check.COMPILER_PLAN.read_bytes())]
    return checks(groups, names)


def at(revision, git):
    """The tests of a commit."""
    rows = git("ls-tree", "-rz", revision, "tests").decode().split("\0")
    blobs = {}
    for row in filter(None, rows):
        header, path = row.split("\t", 1)
        mode, kind, blob = header.split()
        if kind != "blob" or mode not in ("100644", "100755"):
            raise ValueError("non-regular test input")
        blobs[path] = blob
    # One process reads all blobs.
    data = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, check=True, capture_output=True,
                          input="\n".join(blobs.values()).encode() + b"\n").stdout
    texts, start = {}, 0
    for path in blobs:
        end = data.index(b"\n", start)
        size = int(data[start:end].split()[2])
        texts[path] = data[end + 1:end + 1 + size].decode()
        start = end + size + 2
    return Tests(blobs, texts.__getitem__)


def affected(before, after, roots):
    """The checks whose inputs differ between two trees."""
    changed = {(CHECK, name) for name in before.definitions.keys() | after.definitions.keys()
                if before.part(name)[0] != after.part(name)[0]}
    found = set()
    for name, root in roots.items():
        old, new = before.inputs(**root), after.inputs(**root)
        changed -= old.keys() | new.keys()
        if old != new:
            found.add(name)
    # `watch` can't see which parts of check.py a job uses. So a part that no
    # check finds counts for all. A file that none finds is one CI doesn't read.
    return set(roots) if changed else found


def select(before, after, roots):
    """The jobs for a change in tests/. tools/ci_gate.py runs only these."""
    found = affected(before, after, roots)
    examples = {name for name in found if name.startswith(EXAMPLE)}
    return dict(compiler="compiler" in found, regression=sorted(found - examples - {"compiler"}),
                examples=sorted(name.removeprefix(EXAMPLE) for name in examples))


def selection():
    """What readiness selected for this run, or None for everything."""
    if not (text := os.environ.get("CI_SELECTION")):
        return None
    value = json.loads(text)
    if (set(value) != {"compiler", "regression", "examples"} or type(value["compiler"]) is not bool
            or not all(isinstance(value[key], list) and all(isinstance(name, str) for name in value[key])
                       and len(set(value[key])) == len(value[key]) for key in ("regression", "examples"))):
        raise ValueError("invalid selection of checks")
    return value


@contextmanager
def watch(roots):
    """Fail if the work inside reads a file of tests/ that is no input of these checks.

    Linux notes when a file was last read, unless the disk is mounted without
    that. It writes a new time down if the old one is before the last change.
    """
    if os.environ.get("CI_WATCH") == "false":
        yield # tools/local_gate.py runs several shards at once in one checkout.
        return
    folder = ROOT / "tests"
    probe = folder / "check.py"
    os.utime(probe, ns=(0, probe.stat().st_mtime_ns))
    probe.read_bytes()
    if not probe.stat().st_atime_ns:
        if os.environ.get("GITHUB_ACTIONS"):
            raise ValueError("this disk doesn't note when a file was read")
        print("This disk doesn't note when a file was read. Not comparing the files that this job reads.")
        yield
        return
    for cache in folder.rglob("__pycache__"):
        shutil.rmtree(cache) # Python would read these instead.
    files = [path for path in folder.rglob("*") if path.is_file() and not path.is_symlink()]
    for path in files:
        os.utime(path, ns=(0, path.stat().st_mtime_ns))
    yield
    read = {str(path.relative_to(ROOT)) for path in files if path.exists() and path.stat().st_atime_ns}
    tests = here()
    known = {CHECK}
    for root in roots:
        known.update(item for item in tests.inputs(**root) if isinstance(item, str))
    print(f"Read {len(read)} files of tests/. Changes to {len(known)} files start this job.")
    if unknown := sorted(read - known):
        raise ValueError("tools/ci_affected.py doesn't know that this job reads " + ", ".join(unknown)
                         + ". Write its name in full in the Python file that uses it.")


def here():
    files = [str(path.relative_to(ROOT)) for path in (ROOT / "tests").rglob("*")
             if path.is_file() and "__pycache__" not in path.parts]
    return Tests(files, lambda path: (ROOT / path).read_text())
