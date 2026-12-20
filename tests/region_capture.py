"""Replay the three field folds and their nested image and preparation calls."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir
from trusted import capture, kernel, syntax


def challenge(ir, root, entry):
    nodes = ir["nodes"]
    statements = list(capture.chain(capture.ReadTable(nodes), nodes[nodes[root]["right"]]["first"]))
    _, _, result, branch, prepare, store, mark, _ = statements
    image = nodes[branch["left"]]
    cache = nodes[store["left"]]
    cast = nodes[store["right"]]
    state = nodes[mark["left"]]
    shift = nodes[mark["right"]]
    changes = [
        (image, "symbol", prepare["symbol"]),
        (prepare, "symbol", image["symbol"]),
        (nodes[image["first"]], "symbol", result["symbol"]),
        (nodes[prepare["first"]], "symbol", result["symbol"]),
        (nodes[nodes[image["first"]]["next"]], "symbol", result["symbol"]),
        (nodes[nodes[prepare["first"]]["next"]], "symbol", result["symbol"]),
        (nodes[cache["left"]], "right", cast["left"]),
        (nodes[state["left"]], "right", cast["left"]),
        (cache, "symbol", state["symbol"]),
        (nodes[cast["left"]], "symbol", nodes[nodes[image["first"]]["next"]]["symbol"]),
        (mark, "integer", store["integer"]),
        (nodes[shift["right"]], "integer", 21),
    ]
    for edge in entry["fold"]["branches"]:
        loop = nodes[edge["loop"]]
        child = nodes[edge["target"]]
        receiver = nodes[child["first"]]
        key = nodes[receiver["next"]]
        actions = list(capture.chain(capture.ReadTable(nodes), nodes[loop["right"]]["first"]))
        advance = actions[-1]
        changes.extend([
            (loop, "captures", root),
            (child, "symbol", image["symbol"]),
            (child, "type_id", 4),
            (receiver, "symbol", result["symbol"]),
            (nodes[key["left"]], "right", cast["left"]),
            (nodes[nodes[advance["right"]]["left"]], "right", cast["left"]),
            (advance, "left", cast["left"]),
        ])
    reject_ir(ir, root, changes)


def audit(folder, functions):
    book = (folder / "Proof.bendtt").read_text()
    tree = (folder / "Capture.bend").read_text()
    kernel.audit_tree(book, tree, functions)
    changes = [
        ("region0(fold0a(), fold0b(), fold0c())", "region0(fold0a(), fold0c(), fold0b())"),
        ("fields: G.Expr, items: G.Expr", "items: G.Expr, fields: G.Expr"),
        ("G.Share{items}", "G.Share{fields}"),
        ("gate0a(), step0a()", "gate0a(), step0b()"),
        ("G.Power{20n}", "G.Power{21n}"),
    ]
    for before, after in changes:
        assert before in tree
        try:
            kernel.audit_tree(book, tree.replace(before, after), functions)
        except ValueError:
            continue
        raise AssertionError(f"accepted altered field traversal at {before}")
    print(f"Rejected {len(changes)} altered traversal or cache expressions against BendTT")


def check(path):
    folder = Path(path)
    if folder.is_file():
        folder = folder.parent
    if (folder / "module.json").exists():
        members = json.loads((folder / "module.json").read_bytes())["functions"]
        member, = (f for f in members if f["function"] == "cc_region_width")
        folder /= f"function-{member['root']}"
    capture.replay_rows(folder)
    ir, root, body = checked_rows(folder)
    functions = body.evidence["functions"]
    entry = functions[0]
    assert entry["function"] == "cc_region_width" and entry["walk"] == [0, 4] and entry["revision"] == 5
    assert [f["function"] for f in capture.nested_queries(functions)] == ["cc_size_class", "cc_image_fields"]
    assert {"cc_image_type", "cc_memo_prepare"} <= {f["function"] for f in functions}
    sources = {int(k): v.encode() for k, v in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    challenge(ir, root, entry)
    audit(folder, functions)


if __name__ == "__main__":
    check(sys.argv[1])
