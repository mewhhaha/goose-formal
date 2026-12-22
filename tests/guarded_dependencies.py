"""Trace checked calls from the guarded layout scans in a compiler archive.

Run python3 tests/guarded_dependencies.py path/to/module.json. Calls are
source and checked IR dependencies. Inlining can change physical Wasm
calls, so declaration indices below do not imply call or proof coverage.
"""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import manifest
from trusted import layout, modulecheck, syntax
from trusted.capture import row
from trusted.kernel import digest

FLAT, TAIL, PREFIX = "cc_flat_relative_image", "cc_relative_tail_struct", "cc_variable_prefix_frame"
FRAME, COMPONENT = "cc_frame_size", "cc_root_component_size"
RUN, SELF = "cc_self_run", "cc_self_relative_image"


def source_calls(tree):
    if isinstance(tree, tuple) and tree:
        if tree[0] == "call":
            yield tree[1]  # byte offset and name
        for part in tree:
            yield from source_calls(part)


def direct(ir, root, declarations, source):
    """Match every source call site, including repeated calls to one target."""
    name, _, module = declarations[root]
    start = source.locate(row(ir["tokens"], ir["nodes"][root]["token"]))
    parsed = syntax.Parser(source, start - 1).function()
    modulecheck.same(parsed[0][1], name, "source declaration")
    sites, calls = [], []
    for node in manifest.body(ir, root):
        if node["kind"] != 20:
            continue
        symbol = row(ir["symbols"], node["symbol"])
        token = row(ir["tokens"], node["token"])
        modulecheck.same(token["source"], module, "call source")
        position = source.locate(token)
        if symbol["flags"] & 64:
            # The checked IR lowers the .len property to a builtin.
            modulecheck.same((token["text"], source.tokens[position - 1][1]), ("len", "."), "builtin")
            continue
        if node["flags"] & (1 << 33) or not symbol["flags"] & 1:
            raise ValueError(f"unresolved call in {name} at {token['line']}")
        target = symbol["node"]
        callee = declarations[target][0]
        ref = row(ir["nodes"], node["left"])
        modulecheck.same((ref["kind"], ref["token"], ref["symbol"]),
                         (17, node["token"], node["symbol"]), "direct callee")
        modulecheck.same(ir["nodes"][target]["symbol"], node["symbol"], "callee symbol")
        modulecheck.same(token["text"], callee, "callee name")
        sites.append(source.tokens[position])
        calls.append(dict(callee=callee, root=target, line=token["line"], column=token["column"]))
    modulecheck.same(sorted(sites), sorted(source_calls(parsed)), f"call sites in {name}")
    return sorted(calls, key=lambda c: (c["line"], c["column"]))


def closure(edges, start):
    seen, pending = set(), [start]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(edges[name])
    return seen


def checked(path):
    path = Path(path)
    folder, archive, _ = manifest.load_archive(path / "module.json" if path.is_dir() else path, None, None)
    modulecheck.same(archive["optimization"], 2, "compiler optimization")

    def read(filename, sha):
        data = (folder / filename).read_bytes()
        modulecheck.same(digest(data), sha, str(filename))
        return data

    ir = json.loads(read("Checked.json", archive["ir_sha256"]))
    binary = layout.layout(read("Module.wasm", archive["wasm_sha256"]))
    indices = layout.checked_indices(ir, binary, json.loads(read("Stats.json", archive["stats_sha256"])))
    declarations = modulecheck.declarations(ir, Path(ir["sources"][0]).parent)
    members = {entry["root"]: entry for entry in archive["functions"]}
    sources, functions = {}, {}
    pending = []
    for seed in (FLAT, TAIL, PREFIX):
        root, = (i for i, (name, _, _) in declarations.items() if name == seed)
        pending.append(root)
    while pending:
        root = pending.pop()
        name, line, module = declarations[root]
        if name in functions:
            modulecheck.same(functions[name]["root"], root, "ambiguous layout declaration")
            continue
        file = ir["sources"][module]
        if file not in sources:
            sources[file] = syntax.Source(read(file, archive["sources_sha256"][file]))
        calls = direct(ir, root, declarations, sources[file])
        index = indices[root]
        if root in members:
            member = members[root]
            modulecheck.same((member["function"], member["function_index"]), (name, index), "member binding")
        if name in (FLAT, TAIL, PREFIX, FRAME, COMPONENT, RUN, SELF):
            _, signature, _ = binary.body(index)
            result = b"\x7e" if name in (FRAME, COMPONENT) else b"\x7f"
            modulecheck.same(signature, (b"\x7f\x7e", result), f"signature of {name}")
        functions[name] = dict(root=root, index=index, module=Path(file).name, line=line, calls=calls)
        pending.extend(site["root"] for site in calls)

    edges = {name: {site["callee"] for site in fn["calls"]} for name, fn in functions.items()}
    for name, required in ((FLAT, {FRAME}), (FRAME, {FRAME, COMPONENT, TAIL, RUN}), (COMPONENT, {FRAME}),
                           (TAIL, {TAIL, RUN}), (RUN, {SELF}), (PREFIX, {PREFIX, "cc_size_class", "cc_image_type"})):
        if required - edges[name]:
            raise ValueError(f"missing direct call from {name} to {sorted(required - edges[name])}")
    reached = {name: closure(edges, name) for name in edges}
    component = {name for name in reached[FRAME] if FRAME in reached[name]}
    modulecheck.same(component, {FRAME, COMPONENT}, "frame recursion group")
    for name, excluded in ((FRAME, {FLAT}), (TAIL, {FRAME, FLAT}), (PREFIX, {FLAT, FRAME, TAIL, RUN, SELF})):
        if reached[name] & excluded:
            raise ValueError(f"new path from {name} to {sorted(reached[name] & excluded)}")
    graph = dict(ir_sha256=archive["ir_sha256"], wasm_sha256=archive["wasm_sha256"],
                 frame_component=sorted(component), functions=functions)
    return graph, ir, indices, binary, archive


def check(path):
    return checked(path)[0]


if __name__ == "__main__":
    print(json.dumps(check(sys.argv[1]), indent=2))
