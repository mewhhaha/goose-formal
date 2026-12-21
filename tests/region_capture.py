"""Replay the three field folds and their nested image and preparation calls."""
from copy import deepcopy
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir
from trusted import capture, contracts, kernel, syntax


def challenge(ir, root, body, sources):
    functions = body.evidence["functions"]
    nodes = ir["nodes"]
    entry = functions[0]
    roots = {f["function"]: f["root"] for f in functions}

    def statements(fn):
        return list(capture.chain(capture.ReadTable(nodes), nodes[nodes[fn]["right"]]["first"]))

    _, _, result, branch, prepare, store, mark, _ = statements(root)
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
        (state, "type_id", 6),
        (state, "type_id", 9),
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
    # Alter the nested bodies as well as their argument lists at the root.
    # These rows belong to the callee, so a root-only capture misses them.
    _, lookup, _, kind, _, _, publish, _ = statements(roots["cc_image_type"])
    read = nodes[lookup["right"]]
    yes, no = (nodes[nodes[publish[arm]]["first"]] for arm in ("right", "third"))
    returned, = statements(roots["cc_memo_prepare"])
    conditional = nodes[returned["first"]]
    tag, reset = statements(conditional["id"])
    changes.extend([
        (read, "symbol", nodes[kind["right"]]["symbol"]),
        (nodes[read["first"]], "symbol", lookup["symbol"]),
        (yes, "symbol", read["symbol"]),
        (no, "symbol", read["symbol"]),
        (nodes[tag["left"]], "symbol", nodes[reset["left"]]["symbol"]),
        (nodes[reset["left"]], "symbol", nodes[tag["left"]]["symbol"]),
    ])
    reject_ir(ir, root, changes)

    # A different, well-typed literal must be projected, and must then
    # disagree with the archived source at the callee that contains it.
    def last_arg(call):
        return list(capture.chain(capture.ReadTable(nodes), call["first"]))[-1]

    literals = [(last_arg(call), "cc_image_type") for call in (read, yes, no)]
    literals.append((nodes[reset["right"]], "cc_memo_prepare"))
    original = body.modules(manual_translation=True)["Capture.bend"]
    for literal, function in literals:
        literal["integer"] += 1
        try:
            changed = capture.capture_root(ir, root)
            assert changed.modules(manual_translation=True)["Capture.bend"] != original
            try:
                syntax.check_syntax(changed.evidence, changed.checked_rows, sources)
            except ValueError as exc:
                if f"{function} differs from checked syntax" not in str(exc):
                    raise
            else:
                raise AssertionError(f"accepted altered literal at {literal['id']}")
        finally:
            literal["integer"] -= 1
    print(f"Rejected {len(literals)} altered nested literals against the original source")


def check_flags(folder, evidence):
    raw = (folder / "contracts.json").read_bytes()
    contracts.parse_contracts(raw, evidence)
    for ty in (6, 9):
        changed = deepcopy(evidence)
        fields = changed["functions"][0]["projected"]["observed"]
        flags, = (c for f in fields for c in f["table"]["columns"] if c["name"] == "cc_memo_flags")
        assert flags["type"] == 8
        flags["type"] = ty
        try:
            contracts.parse_contracts(raw, changed)
        except ValueError as exc:
            if "expected a u32 flags column" not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted width-cache flags with type {ty}")
    print("Rejected u8 and u64 flags in the width-cache contract")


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
    check_flags(folder, body.evidence)
    challenge(ir, root, body, sources)
    audit(folder, functions)


if __name__ == "__main__":
    check(sys.argv[1])
