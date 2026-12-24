"""Check a recursive query that marks the rows on its path in an i64."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture

ROOT = Path(__file__).resolve().parents[1]
SAME, TRY = "if a == b { return true; }", "if e.a == a && q(s, e.b, b, seen | bit) { return true; }"
MARK, SKIP, ROW = "let bit = 1 << i;", "if (seen & bit) != 0 { continue; }", "let e: const Edge& = s.edges[i];"
QUERY = f"{SAME} for i in 0..s.count {{ {MARK} {SKIP} {ROW} {TRY} }} return false;"
# Other queries that both readers accept, with their parameters. The marks
# can stand alone or follow up to four numbers.
QUERIES = {
    "one": ("seen: i64", "for i in 0..s.count { let bit = 1 << i; if (seen & bit) != 0 { continue; } let e = s.edges[i]; "
                         "if e.a == 7 || e.b == 8 && one(s, seen | bit) { return true; } } return false;"),
    "two": ("a: i64, seen: i64", "if a == 9 { return true; } for i in 0..s.count { let bit = 1 << i; if (seen & bit) != 0 { continue; } "
                                 "let e = s.edges[i]; if e.a == a && two(s, e.b, seen | bit) { return true; } } return false;"),
    # A skipped row after the marks, and a call that reads the record again.
    "four": ("a: i64, b: i64, c: i64, seen: i64",
             "if a == b { return true; } for i in 0..s.count { let bit = 1 << i; if (seen & bit) != 0 { continue; } let e = s.edges[i]; "
             "if e.a != a { continue; } if four(s, e.b, b, s.count, seen | bit) { return true; } } return c == 3;"),
    "five": ("a: i64, b: i64, c: i64, d: i64, seen: i64",
             "if a == b { return true; } for i in 0..s.count { let bit = 1 << i; if (seen & bit) != 0 { continue; } let e = s.edges[i]; "
             "if e.a == a && five(s, e.b, b, c, d, seen | bit) { return true; } } return c == d;"),
}
CALLER = "fn {0}_caller(s: const State&, a: i64) -> bool {{ return {0}(s, {1}0); }}\n"
# A change of the query, and why the auditor and the extractor refuse it.
UNSUPPORTED = {
    "later": (("0..s.count", "1..s.count"), "expected rows from zero to a count", "expected rows from zero to a count"),
    "swapped": (("e.b, b, seen", "b, a, seen"), "an argument reads a slot that the call binds",
                "an argument reads a slot that the call binds"),
    "answers": ((TRY, TRY + " if e.b == 9 { return false; }"), "expected the same answer from every guard",
                "expected the same answer from every guard"),
    "local": ((SKIP, "if (seen & bit) != 0 { return true; }"), "expected a recursion depth cutoff", "expected a recursion depth cutoff"),
    "step": ((TRY, TRY + " let more = bit;"), "expected a guard for a row", "expected a returning guard for a row"),
    "early": ((ROW, ROW + " let deep = q(s, e.b, b, seen | bit);"), "recursive call outside the tests of a row",
              "recursive call outside the tests of a row"),
    "changed": ((MARK, "var bit = 1 << i;"), "expected an immutable binding for a row", "expected an immutable binding for a row"),
    "fixed": (("s.edges[i]", "s.edges[0]"), "expected a row at the nested cursor", "expected a row at the cursor"),
    "otherwise": ((TRY, TRY + " else { return false; }"), "expected a guard for a row", "expected a returning guard for a row"),
    "unmarked": (("(seen & bit)", "(b & bit)"), "expected a recursion depth cutoff", "expected a recursion depth cutoff"),
}


def small_queries(compiler):
    """Each number of parameters, called by itself and by another function."""
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "edges.goose"
        source.write_text("struct Edge { a: i64, b: i64 }\nroot struct State { edges: Edge[>..], count: i64 }\n" + "".join(
            f"recursive fn {name}(s: const State&, {params}) -> bool {{ {body} }}\n"
            + CALLER.format(name, "a, " * params.count(",")) for name, (params, body) in QUERIES.items()))
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}

        def one(name):
            functions = capture.capture_root(ir, roots[name]).evidence["functions"]
            deep, = (f["deep"] for f in functions if "deep" in f)
            assert deep["marks"] is True and len(deep["targets"]) == 1
            run = subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], capture_output=True, text=True)
            assert run.returncode == 0, (name, run.stderr)

        with ThreadPoolExecutor(3) as pool:
            list(pool.map(one, [name + end for name in QUERIES for end in ("", "_caller")]))
    print("Both projections accepted", len(QUERIES), "small queries and their callers")


def unsupported(compiler):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "edges.goose"
        source.write_text("struct Edge { a: i64, b: i64 }\nroot struct State { edges: Edge[>..], count: i64 }\n" + "".join(
            f"recursive fn {name}(s: const State&, a: i64, b: i64, seen: i64) -> bool {{ "
            f"{QUERY.replace(*change).replace('q(s', name + '(s')} }}\n"
            for name, change in [("plain", ("", "")), *((n, c[0]) for n, c in UNSUPPORTED.items())]))
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
        for name, why, reason in [("plain", "", ""), *((n, *c[1:]) for n, c in UNSUPPORTED.items())]:
            root, = [n for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name]
            try:
                capture.capture_root(ir, root["id"])
                error = ""
            except ValueError as exc:
                error = str(exc)
            run = subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], capture_output=True, text=True)
            assert why in error and bool(why) == bool(error), (name, error)
            assert reason in run.stderr and bool(reason) == bool(run.returncode), (name, run)
    print("Both projections accepted a plain query and rejected", len(UNSUPPORTED), "others")


def source_changes(folder):
    """The loop keeps its range, the guards their answer and a call its marks."""
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 29)
    source, item = nodes[loop["left"]], nodes[loop["first"]]
    bit = nodes[nodes[loop["right"]]["first"]]
    skip = nodes[bit["next"]]
    entry = nodes[skip["next"]]
    first = nodes[entry["next"]]
    second = nodes[first["next"]]
    jump = nodes[nodes[skip["right"]]["first"]]
    call = next(n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == nodes[root]["symbol"])
    receiver = nodes[call["first"]]
    reject_ir(ir, root, [
        (loop, "third", loop["right"]), (loop, "next", -1), (source, "integer", 18), (source, "flags", 1024),
        (source, "left", source["right"]), (item, "type_id", 4), (bit, "flags", bit["flags"] | 1), (bit, "type_id", 6),
        (entry, "flags", entry["flags"] | 1), (skip, "third", skip["right"]), (jump, "kind", 34), (jump, "symbol", loop["id"] + 1),
        (first, "third", first["right"]), (second, "right", skip["right"]), (second, "next", bit["id"]),
        (receiver, "symbol", bit["symbol"]), (call, "coerced_type", 5),
    ])


def missing_part(record, part):
    """Without either limit on the count, a row or a shift could fail."""
    conditions = json.loads((ROOT / "examples/optimizer/length-le/conditions.json").read_text())
    conditions[0]["requires"][3] = conditions[0]["requires"][3][part]
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "conditions.json"
        path.write_text(json.dumps(conditions))
        result = subprocess.run([ROOT / "gooxedo", "verify", record["source"], record["function"], "--module", record["module"],
                                 "--auto", "--wasm", "-O2", "--contracts", path], capture_output=True, text=True)
    assert result.returncode and "Safety.total: found no proof that the condition excludes a fault" in result.stderr, result.stderr


def row(a, b, ordered=0):
    return f"[{a}n,0n,0n,{b}n,0n,0n,{ordered}n]"


def check(folder, compiler):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    source_changes(folder)
    small_queries(compiler)
    unsupported(compiler)
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda part: missing_part(record, part), (1, 2)))
    print("Refused a condition without a limit by the table or by the marks")
    path = f"[{row(1, 2)},{row(3, 2)},{row(3, 4, 1)},{row(5, 4, 1)}]"
    ask = lambda count, a, b, seen=0: f"{path},{count}n,{a}n,0n,{b}n,0n,{seen}n"
    fault = "S.Fault{}"
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    check_examples(folder, [
        (ask(4, 1, 2), True, True), (ask(4, 1, 3), True, True), (ask(4, 1, 4), True, True), (ask(4, 4, 1), True, False),
        (ask(4, 1, 5), True, False), (ask(4, 3, 1), True, True), (ask(1, 1, 3), True, False), (ask(4, 1, 4, 2), True, False),
        (ask(4, 1, 2, 1), True, False), (ask(5, 7, 7), True, True), (ask(5, 1, 5), False, fault), (ask(5, 1, 4), False, True),
        (ask(0, 1, 2), True, False),
    ])
    reject_wasm(folder, record, [
        ("skip the free rows", "834200510d00", "834200520d00"), ("start at the second row", "4200210a20", "4201210a20"),
        ("pass over a row", "200a42017c", "200a42027c"), ("answer after the loop", "410021060c000b2007", "410121060c000b2007"),
    ], goal="inner_level")
