"""Resolve plain imports independently and bind dependency order to the checked IR."""
import os
from pathlib import Path
import re
import shutil

from .capture import row, chain
from .frontend import require
from .kernel import digest, nat, vector
from .syntax import source_file

FORMAT = "gooxedo-modules-1"
LIBRARIES = ("Binding.bend", "Modules.bend")
ALL_SOURCES = True


def standard_library():
    if os.environ.get("GOOSE_STDLIB"):
        return Path(os.environ["GOOSE_STDLIB"]).resolve()
    local = Path(__file__).resolve().parents[2] / "goose-to-wasm/build/bin/goosew"
    executable = shutil.which(os.environ.get("GOOSEW", str(local) if local.is_file() else "goosew"))
    require(executable, "set GOOSE_STDLIB for standard library imports")
    return Path(executable).resolve().parent / "stdlib"


def imports(tokens):
    depth = 0
    for pos, (_, word) in enumerate(tokens):
        if word == "{":
            depth += 1
        elif word == "}":
            depth -= 1
            require(depth >= 0, "unbalanced module")
        elif not depth:
            require(word != "namespace", "unsupported module namespace")
            if word == "import":
                name = tokens[pos + 1][1]
                require(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name) and tokens[pos + 2][1] == ";",
                        "expected plain module import")
                yield pos + 1, name
    require(not depth, "unbalanced module")


def collect(a, archive=None):
    # Keep extra imports local to this projection. Enabling this alongside
    # another proof must not change the other proof's replay inputs.
    paths = [Path(p) for p in a.paths]
    sources = dict(a.sources)
    extra = {}
    if archive is not None:
        require(a.paths[0] == archive["source"], "module root mismatch")
    for idx, path in enumerate(paths):
        if idx not in sources and path.suffix == ".goose":
            data = path.read_bytes()
            extra[str(path)] = digest(data)
            if archive is not None:
                require(extra[str(path)] == archive["sources_sha256"][str(path)], f"changed source {path}")
            sources[idx] = source_file(data)
    modules = {}
    seen = set()
    for module in a.nodes:
        if module["kind"] == 0:
            idx = row(a.tokens, module["token"])["source"]
            require(idx in sources and idx not in modules and
                    sources[idx].locate(row(a.tokens, module["token"])) == 0,
                    "invalid or duplicate module")
            modules[idx] = module
    require(modules.keys() == sources.keys() and 0 in modules, "missing module")
    require(all(p.suffix == ".goose" if i in modules else p.suffix == ".h" for i, p in enumerate(paths)),
            "unexpected module file")
    root = paths[0].parent
    discovery, order, edges = {}, [], {}

    def visit(path):
        if path in discovery:
            idx = discovery[path]
            require(idx in order, "cyclic import")
            return idx
        # The independent traversal must agree with the source numbers
        # assigned on first discovery, including repeated dependencies.
        idx = len(discovery)
        require(idx in modules and paths[idx] == path, f"wrong module resolution for {path}")
        discovery[path] = idx
        checked = [n for n in chain(a.nodes, modules[idx]["first"]) if n["kind"] == 1]
        source = list(imports(sources[idx].tokens))
        require(len(checked) == len(source), "wrong import count")
        edges[idx] = []
        for n, (pos, name) in zip(checked, source):
            require(n["token"] == n["aux"] == n["integer"] and not n["flags"] and
                    all(n[k] == -1 for k in ("left", "right", "third", "first", "origin")) and
                    row(a.tokens, n["token"])["source"] == idx and
                    sources[idx].locate(row(a.tokens, n["token"])) == pos and n["id"] not in seen, "wrong import row")
            seen.add(n["id"])
            filename = name + ".goose"
            target = root / filename
            if not target.is_file():
                target = standard_library() / filename
            require(target.is_file() and target.resolve() == target, f"missing or aliased module {name}")
            edges[idx].append((n["id"], visit(target)))
        order.append(idx)
        return idx

    visit(paths[0].resolve())
    require(len(discovery) == len(modules), "unreachable module")
    require(seen == {n["id"] for n in a.nodes if n["kind"] == 1}, "unlinked import")
    ranks = {idx: rank for rank, idx in enumerate(order)}
    shapes = [[ranks[target] for _, target in edges[idx]] for idx in order]
    a.counts.update(modules=len(order), imports=len(seen))
    return dict(order=order, edges=edges, shapes=shapes, extra_sources_sha256=extra)


def proofs(shapes):
    lines = ["import Base", "import ./Modules.bend as M", ""]
    for i, deps in enumerate(shapes):
        args = f"{i}n,[" + ",".join(f"{d}n" for d in deps) + "]"
        lines.extend([f"def ready{i}() -> M.Ready({args}):", f"  M.checked({args},{{==}})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(line for line in proof.read_text().splitlines() if line.startswith("ready"))
    for i, deps in enumerate(shapes):
        expected = f"ready{i} : (Modules_3a_Ready +{nat(i)} +{vector(map(nat, deps))}) ="
        require(expected in lines, f"wrong kernel dependencies for module rank {i}")
