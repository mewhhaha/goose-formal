"""Run a cache-writing table walk through its model, its captured source and its optimized code.

Run python3 tests/receiver_walk.py path/to/goals. The folder comes from
gooxedo goals for cg_frame_owner with --wasm -O2. The walk queries
cg_byte_record on every visit, and that query can write a memo before the
next link is loaded. This checks selected tables, not a general theorem.
"""
import json
from pathlib import Path
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel, syntax
from changes import checked_rows, reject_ir
from receiver_tables import check_changes, evaluate, links, program_files, reject_links, replace

NAME = "cg_frame_owner"
CASES = "ReceiverWalk.bend"


def outcomes():
    """The answer and the memos written to structs, from an independent reading of the source."""
    no = lambda i: (i, (i + 1) << 16 | 1)
    return {
        "chain": (True, [no(13), no(14)]),
        "exhausted": (False, [no(13)]),
        "negative": (False, [no(13)]),
        "skipped": (False, [no(13)]),
        "missing": None,
        "frozen": (True, []),
        "cycle": None,
        "scalar": (False, []),
        "outside": (False, []),
    }


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    entry = body.evidence["functions"][0]
    assert entry["function"] == NAME and entry["walk"] == [0, 4]
    walk = entry["receiver_walk"]
    nodes = ir["nodes"]
    loop = nodes[walk["loop"]]
    guard, step = capture.chain(capture.ReadTable(nodes), nodes[loop["right"]]["first"])
    choice, link = nodes[guard["left"]], nodes[step["right"]]
    query, tail = nodes[choice["left"]], nodes[choice["right"]]
    receiver = nodes[query["first"]]
    index = nodes[link["left"]]
    inner = nodes[index["right"]]
    exit_ = nodes[nodes[guard["right"]]["first"]]
    reject_ir(ir, root, [
        (guard, "next", -1), (guard, "third", exit_["id"]), (guard, "captures", root), (guard, "type_id", 1),
        (choice, "integer", 52), (nodes[guard["right"]], "next", step["id"]), (exit_, "kind", 34),
        (step, "integer", 37), (step, "next", guard["id"]), (nodes[step["left"]], "symbol", receiver["symbol"]),
        (link, "type_id", 5), (index, "right", tail["right"]), (inner, "type_id", 4),
        (nodes[nodes[inner["left"]]["right"]], "symbol", receiver["symbol"]),
        (receiver, "type_id", 5), (nodes[receiver["next"]], "type_id", 4),
    ])
    sources = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(body.evidence, body.checked_rows, sources)
    return body


def projections(body, folder):
    """Changed projections and models that still have the original types."""
    entry = body.evidence["functions"][0]
    state, answer = (f"G.Second{{G.Name{{{entry['receiver_walk'][k]}n}}}}" for k in ("state", "answer"))
    source = (folder / "Capture.bend").read_text()
    # The query's result is bound by the exit and then by the step.
    head, found, step = source.split(f"G.Let{{0n, {answer}, ")
    lost = f"G.Let{{0n, {state}, "
    kept = f"G.Let{{0n, {answer}, "
    model = (folder / "Model.bend").read_text()
    links = "S.apply(~S.column, S.member(v4, 5n), S.apply(~S.pair, v2, S.word(16n)))"
    assert model.count(links) == 2
    return {
        "source loses the write on exit": ("source", {"Capture.bend": head + lost + found + kept + step},
                                           {"negative"}),
        "source loses the write on a step": ("source", {"Capture.bend": head + kept + found + lost + step},
                                             {"chain", "exhausted", "skipped"}),
        "model loses the write on exit": ("model", {"Model.bend": replace(
            model, "S.apply(~S.pair, S.bit(False{}), v4)", "S.apply(~S.pair, S.bit(False{}), v0)")},
            {"negative"}),
        "model loses the write on a step": ("model", {"Model.bend": replace(
            model, "walk(n, v4, v1, next, ", "walk(n, v0, v1, next, ")}, {"chain", "exhausted", "skipped"}),
        "model keeps a stale cursor": ("model", {"Model.bend": replace(
            model, "walk(n, v4, v1, next, ", "walk(n, v4, v1, v2, ")}, {"chain", "exhausted", "skipped", "frozen"}),
        "model evaluates the skipped tail": ("model", {"Model.bend": replace(
            model, "S.choose(S.first(v3), S.apply(~S.pair, S.bit(True{}), v4), ",
            "S.choose(S.binary(S.And{}, S.Exact{}, S.seq(" + links + ", S.bit(False{})), S.first(v3)), "
            "S.apply(~S.pair, S.bit(True{}), v4), ")}, {"skipped"}),
    }


def guarded_source(selfhost, work):
    """Copy the compiler with a query before the walk.

    The model then holds two bindings of the receiver when the loop starts.
    The query answers false on every trial, so the expected results stay.
    """
    source = work / "selfhost"
    shutil.copytree(selfhost, source)
    (work / "native").symlink_to(Path(selfhost).resolve().parent / "native")
    path = source / "codegen.goose"
    text = path.read_text()
    head, tail = text.split(f"fn {NAME}(", 1)
    entry = "    var current = id;\n"
    path.write_text(head + f"fn {NAME}(" +
                    tail.replace(entry, "    if cg_byte_record(p, id) { return false; }\n" + entry, 1))
    assert path.read_text() != text
    return source


def variants(query):
    """Changed instructions for a wrong step, exit or stored memo."""
    return [
        # The final local.set of the loop stores the next cursor.
        ("machine keeps a stale cursor", "", "2802 00ac 2109 0c00", "2802 00ac 210c 0c00",
         {"chain", "exhausted", "skipped", "frozen"}),
        # A true answer must leave before the caller loads the tail.
        ("machine evaluates the skipped tail", "", "10a013 047f 4101 05", "10a013 047f 4100 05", {"skipped"}),
        # The call passes the live cursor. The first type is a stale one.
        ("machine queries the first type", "", "2000 2009 10a013", "2000 2001 10a013", {"chain", "skipped"}),
        # The miss forwards false to the setter with predicate zero.
        ("machine stores another memo", query, "0b0b 2000 2001 4200 4100 109f13", "0b0b 2000 2001 4201 4100 109f13",
         {"chain", "exhausted", "negative", "skipped"}),
    ]


def bindings(folder, work, target):
    """The kernel terms must name the same loops, query and calls as the module."""
    book, raw, calls, callees, query = links(folder, work, target)
    root = dict(function_index=-1, parameters=["i32", "i64"], results=["bool"], calls=calls, callees=callees,
                index_encoding="uleb2", nested=[query], cursor=True)
    kernel.audit_links(book, raw, root)
    leaf = next(i for i, _ in calls if i != query)
    changes = [(book, {k: v for k, v in root.items() if k != "cursor"}), (book, dict(root, cursor=1)),
               (book, dict(root, scan=query)), (book, dict(root, results=["i64"])),
               (book, dict(root, nested=[leaf])), (book, dict(root, nested=[query, leaf])),
               (book, {k: v for k, v in root.items() if k != "nested"}), (book, dict(root, calls=calls[1:]))]
    for name in ("cursor__loop", f"field__loop{query}", "queries"):
        assert f"\nTarget_3a_{name} : " in book
        changes.append((book.replace(f"\nTarget_3a_{name} : ", f"\nTarget_3a_other_{name} : "), root))
    reject_links(raw, changes)


def check_guarded(folder):
    """Check the walk after a query, from the goals of guarded_source."""
    folder = Path(folder)
    capture.replay_rows(folder)
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        _, _, files = program_files(folder, work / "base")
        wrong = evaluate(CASES, outcomes(), work, "guarded", files)
        assert not wrong, wrong
    print("Checked a receiver walk that starts after another query")


def check(folder):
    folder = Path(folder)
    capture.replay_rows(folder)
    body = source_changes(folder)
    check_changes(CASES, outcomes(), folder, projections(body, folder), variants, bindings)


if __name__ == "__main__":
    check(sys.argv[1])
