"""Run a recursive, cache-writing query through its model, its captured source and its optimized code.

Run python3 tests/record_image.py path/to/goals. The folder comes from
gooxedo goals for cg_record_image with --wasm -O2. The answer of one
call is the last argument of its own cache write, so the child's writes
must finish first. This checks selected tables, not a general theorem.
"""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel, syntax
from changes import checked_rows, reject_ir
from receiver_tables import check_changes, links, reject_links, replace

NAME = "cg_record_image"
CASES = "RecordImageTrials.bend"


def outcomes():
    """The answer and the memos written to structs, from an independent reading of the source."""
    # Two bits per predicate: a set flag, then the answer. The byte record
    # answer is always false here. The image answer is predicate two.
    byte = lambda i: (i, (i + 1) << 16 | 1)
    image = lambda i, answer: (i, (i + 1) << 16 | 1 | (3 if answer else 1) << 4)
    return {
        "nested": (True, [image(14, True), image(13, True)]),
        "plain": (False, [image(14, False), image(13, False)]),
        "unbounded": (True, [image(13, True)]),
        "bounded": (False, [image(13, False)]),
        "variable": (True, [image(13, True)]),
        "fixed": (False, [image(13, False)]),
        "cached": (True, []),
        "child": (True, [image(13, True)]),
        "bytes": (False, []),
        "negative": (False, [byte(13)]),
        "missing": None,
        "deeper": None,
        "frozen": (True, []),
        "cycle": None,
        "scalar": (False, []),
        "outside": (False, []),
    }


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    entry = body.evidence["functions"][0]
    plan = entry["descent_query"]
    assert entry["function"] == NAME and entry["walk"] == [0, 4]
    assert (plan["keys"], plan["links"]) == (5, 4)
    nodes = ir["nodes"]
    table = capture.ReadTable(nodes)
    child = nodes[plan["target"]]
    result = list(capture.chain(table, nodes[nodes[root]["right"]]["first"]))[-1]
    setter = nodes[result["first"]]
    receiver, key, slot, either = capture.chain(table, setter["first"])
    enum = nodes[either["left"]]
    owner, tail = capture.chain(table, child["first"])
    assert nodes[either["right"]] is child
    reject_ir(ir, root, [
        (result, "kind", 34), (result, "next", result["id"]), (setter, "type_id", 5), (setter, "captures", root),
        (setter, "symbol", child["symbol"]), (receiver, "symbol", key["symbol"]), (receiver, "next", slot["id"]),
        (key, "type_id", 4), (key, "coerced_type", 5), (slot, "next", -1), (slot, "type_id", 4),
        (either, "integer", 52), (either, "type_id", 5), (either, "coerced_type", 1), (enum, "type_id", 5),
        (child, "type_id", 5), (child, "captures", root), (child, "symbol", setter["symbol"]),
        (owner, "symbol", key["symbol"]), (owner, "next", -1), (tail, "type_id", 6), (tail, "symbol", owner["symbol"]),
    ])
    sources = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    return body


def projections(folder):
    """Changed projections and models that still have the original types."""
    source = (folder / "Capture.bend").read_text()
    model = (folder / "Model.bend").read_text()
    link = "S.apply(~S.column, S.member(v3, 4n), S.apply(~S.pair, S.apply(~S.column, S.member(v3, 5n), " \
           "S.apply(~S.pair, v1, S.word(16n))), S.word(10n)))"
    known = "S.choose(S.binary(S.SignedGe{}, S.Exact{}, v4, S.word(0n)), "
    return {
        "source loses the child's writes": ("source", {"Capture.bend": replace(
            source, "G.Let{0n, G.Second{G.Name{42n}}, G.Call{6n, ", "G.Let{0n, G.Name{0n}, G.Call{6n, ")},
            {"nested", "plain"}),
        "source caches the wrong answer": ("source", {"Capture.bend": replace(
            source, "G.Let{21n, G.First{G.Name{42n}}, ", "G.Let{21n, G.Not{G.First{G.Name{42n}}}, ")},
            {"nested", "plain", "variable", "fixed", "child", "frozen"}),
        "model loses the child's writes": ("model", {"Model.bend": replace(
            model, "fn624152(v8, v1, ", "fn624152(v3, v1, ")}, {"nested", "plain"}),
        "model recurs on its own key": ("model", {"Model.bend": replace(
            model, "query0(n, v3, S.widen32(v6), ", "query0(n, v3, v1, ")},
            {"nested", "plain", "fixed", "child", "frozen"}),
        "model reads the tail of a cached answer": ("model", {"Model.bend": replace(
            model, known, known.replace("v4, ", f"S.seq({link}, v4), "))}, {"cached", "child"}),
    }


def variants(query):
    """Changed instructions for a wrong key, answer or skipped lookup."""
    return [
        # The setter's predicate is on the stack before the child runs.
        ("machine stores another memo", "", "2000 2001 4202 2000 2003 ac10 a913", "2000 2001 4201 2000 2003 ac10 a913",
         {"nested", "plain", "variable", "fixed", "child"}),
        ("machine misreads a cached answer", "", "0d00 2007 4201 5121 02", "0d00 2007 4200 5121 02",
         {"cached", "child"}),
        # A variable enum is an answer of its own.
        ("machine loses the enum's answer", "", "10a9 1304 7f41 0105", "10a9 1304 7f41 0005", {"variable"}),
    ]


def bindings(folder, work, target):
    """The kernel terms must name the same recursive call, query and calls as the module."""
    book, raw, calls, callees, query = links(folder, work, target)
    digits, = re.findall(r"^def recursion\(\) -> W\.Immediate:\n  W\.Groups\{(\d+)n, (\d+)n\}", target, re.M)
    main = int(digits[0]) + 128 * int(digits[1])
    entry, = [c for c in callees if c["function_index"] == main]
    root = dict(entry, calls=calls, callees=[c for c in callees if c is not entry], index_encoding="uleb2",
                recursive=True, descent=True, nested=[query])
    kernel.audit_links(book, raw, root)
    changes = [(book, {k: v for k, v in root.items() if k != name}) for name in ("descent", "recursive", "nested")]
    changes += [(book, dict(root, **{name: value})) for name, value in [
        ("descent", 1), ("recursive", 1), ("cursor", True), ("scan", query), ("results", ["i64"]),
        ("nested", [main]), ("nested", [query, main]), ("calls", calls + [[main, 2]]),
        ("calls", [c for c in calls if c[0] != main])]]
    for name in ("direct", "recursion", f"field__loop{query}", "queries"):
        assert f"\nTarget_3a_{name} : " in book
        changes.append((book.replace(f"\nTarget_3a_{name} : ", f"\nTarget_3a_other_{name} : "), root))
    reject_links(raw, changes)


def check(folder):
    folder = Path(folder)
    capture.replay_rows(folder)
    source_changes(folder)
    check_changes(CASES, outcomes(), folder, projections(folder), variants, bindings)


if __name__ == "__main__":
    check(sys.argv[1])
