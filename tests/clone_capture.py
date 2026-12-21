"""Check depth, early exits and receiver flow in the archived clone query."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir
from trusted import capture, kernel, syntax


def challenge(ir, root, body, sources):
    nodes = ir["nodes"]
    table = capture.ReadTable(nodes)
    plan = body.evidence["functions"][0]["fold"]

    def items(n):
        return list(capture.chain(table, n["first"]))

    def block(n, arm="right"):
        return items(nodes[n[arm]])

    _, lookup, _, image, cutoff, _, result, _, publish, _ = block(nodes[root])
    getter = nodes[lookup["right"]]
    early, positive = block(image)
    written, = block(early)
    limit, = block(cutoff)
    choose, = block(publish)
    yes, = block(choose)
    no, = block(choose, "third")
    changes = [
        (items(getter)[2], "integer", 19),
        (nodes[image["left"]], "symbol", getter["symbol"]),
        (nodes[nodes[cutoff["left"]]["right"]], "integer", 65),
        (nodes[limit["first"]], "integer", 0),
        (nodes[positive["first"]], "integer", 0),
        (nodes[result["right"]], "integer", 1),
    ]
    for branch in (early, publish):
        changes.append((nodes[nodes[branch["left"]]["right"]], "integer", 1))
    for setter in (written, yes, no):
        receiver, key, shift, code = items(setter)
        changes.extend([
            (receiver, "symbol", result["symbol"]),
            (key, "symbol", result["symbol"]),
            (shift, "integer", 20),
            (code, "integer", 3 - code["integer"]),
        ])

    source_changes = []
    for target in (plan["array"], *(edge["target"] for edge in plan["branches"])):
        call = nodes[target]
        receiver, key, increment = items(call)
        one = nodes[increment["right"]]
        changes.extend([
            (call, "symbol", getter["symbol"]),
            (call, "type_id", 4),
            (receiver, "symbol", result["symbol"]),
            (nodes[increment["left"]], "symbol", result["symbol"]),
            (one, "integer", 2),
        ])
        source_changes.append((one, "2"))
        if target == plan["array"]:
            changes.append((nodes[key["left"]], "left", increment["left"]))
        else:
            changes.append((nodes[key["left"]], "right", increment["left"]))

    for mode, edge in enumerate(plan["branches"]):
        loop = nodes[edge["loop"]]
        test, advance = block(loop)
        success, stop = block(test)
        assert edge["stop"] == stop["id"] and stop["symbol"] == loop["id"]
        changes.extend([
            (nodes[nodes[loop["left"]]["right"]], "integer", 1),
            (loop, "captures", root),
            (nodes[success["right"]], "integer", 0),
            (stop, "symbol", root),
            (stop, "kind", 35),
            (stop, "next", advance["id"]),
            (advance, "left", success["left"]),
            (nodes[nodes[advance["right"]]["left"]], "right", success["left"]),
        ])
        source_changes.append((stop, "continue"))
        if mode == 0:
            pad = nodes[nodes[test["left"]]["left"]]
            changes.append((nodes[pad["right"]], "integer", 1))
    reject_ir(ir, root, changes)

    # Replay against a separate copy of the source bytes. Mutate one
    # recursive depth or loop jump while keeping every checked row intact.
    for node, replacement in source_changes:
        token = ir["tokens"][node["token"]]
        source = token["source"]
        lines = sources[source].splitlines(keepends=True)
        line, start = token["line"] - 1, token["column"] - 1
        old = token["text"].encode()
        assert lines[line][start:].startswith(old)
        lines[line] = lines[line][:start] + replacement.encode() + lines[line][start + len(old):]
        try:
            syntax.check_syntax(body.evidence, body.checked_rows, {**sources, source: b"".join(lines)})
        except ValueError:
            continue
        raise AssertionError(f"accepted changed source at line {line+1}")
    print(f"Rejected {len(source_changes)} source changes to recursive depths and exits")


def audit(folder, functions):
    book = (folder / "Proof.bendtt").read_text()
    tree = (folder / "Capture.bend").read_text()
    kernel.audit_tree(book, tree, functions)
    # Ensure each quoted argument, visit and exit is tied to the checked tree.
    changes = [
        ("region0(fold0a(), fold0b(), fold0c())", "region0(fold0a(), fold0c(), fold0b())"),
        ("fields: G.Expr, variants: G.Expr", "variants: G.Expr, fields: G.Expr"),
        ("gate0a(), step0a()", "gate0a(), step0b()"),
        ("G.ShortFold{", "G.Fold{"),
        ("G.Name{2n}, G.Integer{64n}", "G.Name{2n}, G.Integer{65n}"),
        ("G.Name{2n}, G.Integer{0n}", "G.Name{2n}, G.Integer{1n}"),
        ("G.Integer{18n}", "G.Integer{19n}"),
    ]
    for before, after in changes:
        assert before in tree
        try:
            kernel.audit_tree(book, tree.replace(before, after), functions)
        except ValueError:
            continue
        raise AssertionError(f"accepted altered clone projection at {before}")
    print(f"Rejected {len(changes)} changes to the quoted clone projection")


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_bytes())["functions"]
        member, = (f for f in members if f["function"] == "cc_needs_clone")
        folder /= f"function-{member['root']}"
    capture.replay_rows(folder)
    ir, root, body = checked_rows(folder)
    functions = body.evidence["functions"]
    entry = functions[0]
    assert entry["function"] == "cc_needs_clone" and entry["walk"] == [0, 4] and entry["revision"] == 5
    assert entry["fold"]["depth"] == 2 and len(entry["fold"]["branches"]) == 3
    assert [f["function"] for f in capture.nested_queries(functions)] == ["cc_size_class", "cc_image_fields"]
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    challenge(ir, root, body, sources)
    audit(folder, functions)


if __name__ == "__main__":
    check(sys.argv[1])
