"""Check a new row that is put at a counter: reuse a spare row or append one."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel, slots

ROOT = Path(__file__).resolve().parents[1]
HEAD = """struct Row { a: i64, b: i64 }
struct Box { rows: Row[>..]&, used: i64, other: Row[>..]&, count: i64 }
"""
SAFE = "let r = Row { a: a, b: b };"
LESS = "if p.used < p.rows.len { p.rows[p.used] = r; } else { p.rows.push(r); }"
SAME = "if p.used == p.rows.len { p.rows.push(r); } else { p.rows[p.used] = r; }"
ACCEPTED = {
    "less": f"{SAFE} {LESS} p.used += 1;",
    "same": f"{SAFE} {SAME} p.used += 1;",
    "raise": f"{SAFE} {LESS} p.used++;",
    "guarded": f"if a < 0 || p.used < 0 {{ return; }} {SAFE} {SAME} p.used += 1;",
}
REFUSED = {
    "past": f"{SAFE} if p.used <= p.rows.len {{ p.rows[p.used] = r; }} else {{ p.rows.push(r); }} p.used += 1;",
    "more": f"{SAFE} if p.used > p.rows.len {{ p.rows[p.used] = r; }} else {{ p.rows.push(r); }} p.used += 1;",
    "crossed": f"{SAFE} if p.used < p.rows.len {{ p.rows.push(r); }} else {{ p.rows[p.used] = r; }} p.used += 1;",
    "size_of_other": f"{SAFE} if p.used < p.other.len {{ p.rows[p.used] = r; }} else {{ p.rows.push(r); }} p.used += 1;",
    "store_in_other": f"{SAFE} if p.used < p.rows.len {{ p.other[p.used] = r; }} else {{ p.rows.push(r); }} p.used += 1;",
    "push_to_other": f"{SAFE} if p.used < p.rows.len {{ p.rows[p.used] = r; }} else {{ p.other.push(r); }} p.used += 1;",
    "store_at_other": f"{SAFE} if p.used < p.rows.len {{ p.rows[p.count] = r; }} else {{ p.rows.push(r); }} p.used += 1;",
    "test_other": f"{SAFE} if p.count < p.rows.len {{ p.rows[p.used] = r; }} else {{ p.rows.push(r); }} p.used += 1;",
    "raise_other": f"{SAFE} {LESS} p.count += 1;",
    "twice": f"{SAFE} {LESS} p.used += 2;",
    "lower": f"{SAFE} {LESS} p.used -= 1;",
    "kept": f"{SAFE} {LESS}",
    "early": f"{SAFE} p.used += 1; {LESS}",
    "later": f"{SAFE} {LESS} p.used += 1; p.count = 0;",
    "before": f"p.count = 0; {SAFE} {LESS} p.used += 1;",
    "repeated": f"{SAFE} {LESS} p.used += 1; {LESS} p.used += 1;",
    "no_append": f"{SAFE} if p.used < p.rows.len {{ p.rows[p.used] = r; }} p.used += 1;",
    "two_pushes": f"{SAFE} if p.used < p.rows.len {{ p.rows[p.used] = r; }} else {{ p.rows.push(r); p.rows.push(r); }} p.used += 1;",
    "changed_row": f"var r = Row {{ a: a, b: b }}; r.a = 3; {LESS} p.used += 1;",
    "row_of_table": f"let r = p.other[a]; {LESS} p.used += 1;",
    "shifted": f"{SAFE} if p.used < p.rows.len {{ p.rows[p.used + 0] = r; }} else {{ p.rows.push(r); }} p.used += 1;",
}


def shapes(compiler):
    """Only the exact statements may use this shape."""
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "rows.goose"
        cases = {**ACCEPTED, **REFUSED}
        source.write_text(HEAD + "".join(f"fn {name}(p: Box&, a: i64, b: i64) {{ {body} }}\n" for name, body in cases.items())
                          + f"fn foreign(p: Box&, q: Box&, a: i64, b: i64) {{ {SAFE} {LESS} q.used += 1; }}\n")
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3 and n["origin"] < 0}
        for name in ACCEPTED:
            plan = capture.capture_root(ir, roots[name]).extension
            assert (plan["table"], plan["count"]) == (0, 1) and "row" in plan, (name, plan)
            subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], check=True, stdout=subprocess.DEVNULL)
        for name in (*REFUSED, "foreign"):
            try:
                found = capture.capture_root(ir, roots[name])
            except ValueError:
                pass
            else:
                raise AssertionError(f"accepted {name}: {found.extension}")
            # The generator of the model refuses the same functions.
            run = subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], capture_output=True)
            assert run.returncode, f"the generator accepted {name}"
    print("Accepted", len(ACCEPTED), "row slots and rejected", len(REFUSED) + 1, "other shapes")


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    nodes, tokens, plan = ir["nodes"], ir["tokens"], body.extension
    local, = [n for n in nodes.values() if n["kind"] == 10 and n["right"] == plan["row"]]
    statements = [local, nodes[local["next"]], nodes[nodes[local["next"]]["next"]]]
    owner = nodes[nodes[root]["first"]]["symbol"]
    text = lambda n: tokens[n["token"]]["text"]
    m = slots.row_write(nodes.__getitem__, text, statements, owner)
    equal = m["equal"]
    pushed = nodes[m["push"]["first"]]
    item, stored = nodes[pushed["next"]], nodes[m["store"]["right"]]
    count, table = m["count"], m["table"]
    at = nodes[m["place"]["right"]]
    first = nodes[m["literal"]["first"]]
    reject_ir(ir, root, [
        (count, "symbol", table["symbol"]), (at, "symbol", table["symbol"]), (table, "symbol", count["symbol"]),
        (item, "symbol", owner), (stored, "symbol", owner), (item, "type_id", 5), (stored, "coerced_type", 5),
        (m["test"], "integer", 39 if equal else 37), (m["test"], "integer", 40), (m["test"], "right", m["test"]["left"]),
        (m["choice"], "right", m["choice"]["third"]), (m["choice"], "third", m["choice"]["right"]), (m["choice"], "third", -1),
        (m["choice"], "next", -1), (local, "next", m["step"]["id"]), (local, "flags", local["flags"] | 1),
        (m["store"], "integer", 34), (m["store"], "left", at["id"]), (m["push"], "first", item["id"]),
        (m["step"], "integer", 35), (m["step"], "left", table["id"]), (nodes[m["step"]["right"]], "integer", 2),
        (first, "next", -1), (m["literal"], "type_id", 5),
    ])


def changed_receipts(folder, receipt):
    """The evidence must name the captured row, its table and its counter."""
    signature = receipt["signature"]
    plan = signature["extension"]
    assert set(plan) == {"table", "count", "row"}
    assert {"linear_store", "linear_load", "copied_load", "current_load", "column_load"} <= set(receipt["checks"])
    cases = [None, {}, True, {**plan, "extra": 0}, {**plan, "table": plan["count"], "count": plan["table"]}]
    cases += [{**plan, key: value + delta} for key, value in plan.items() for delta in (-1, 1)]
    cases += [{k: v for k, v in plan.items() if k != key} for key in plan]
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        path = case / "capture.json"
        evidence = json.loads(path.read_bytes())

        def audit(changed):
            kernel.audit(case, receipt["wasm"], changed, receipt["function"], receipt.get("contracts"))

        audit(signature)
        for wrong in cases:
            for both in (False, True):
                changed = {**signature, "extension": wrong}
                function = evidence["functions"][0]
                function["extension"] = wrong if both else plan
                if wrong is None:
                    del changed["extension"]
                    if both:
                        del function["extension"]
                path.write_text(json.dumps(evidence))
                try:
                    audit(changed)
                except (ValueError, KeyError, TypeError):
                    pass
                else:
                    raise AssertionError(f"accepted {wrong}")
    print("Rejected", 2 * len(cases), "changed descriptions of the row and its place")


BODIES = {
    "push_instantiation": [
        ("reuse at the length", "42208853450d00", "42208857450d00"),
        ("one field twice", "41086a21052002210a", "41086a21052001210a"),
        ("rows of eight bytes", "a74104746a2105", "a74103746a2105"),
        ("half a row", "411010fd174110fc0a00000c01", "411010fd174108fc0a00000c01"),
        ("append after the store", "fc0a00000c010b", "fc0a00000c000b"),
        ("count twice", "42017c210a", "42027c210a"),
        ("lose the append", "20052006360204", "20052005360204"),
    ],
    "life_push_future": [
        ("reuse at the length", "42208851450d00", "42208852450d00"),
        ("one field twice", "41206a21092003210e", "41206a21092004210e"),
        ("scope as the frame", "41a0146a410810fd17", "41a8146a410810fd17"),
        ("ignore the discovery", "0b450d000c010b", "0b450d000c000b"),
        ("short rows", "a741346c6a2108", "a741306c6a2108"),
        ("count twice", "42017c210e", "42027c210e"),
        ("lose the append", "2008200a360204", "20082008360204"),
    ],
}


def check(folder, compiler=None):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/row_slot.mjs", folder], check=True)
    source_changes(folder)
    changed_receipts(folder, receipt)
    reject_wasm(folder, receipt, BODIES[receipt["function"]], isolated=True)
    if compiler is not None:
        shapes(compiler)
