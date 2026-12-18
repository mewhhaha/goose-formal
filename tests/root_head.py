"""Exercise the two signed paths and the exact/wasm overflow boundary."""
import json

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    unary, = [v for v in nodes.values() if v["kind"] == 18 and v["integer"] == 22
              and nodes[v["left"]]["kind"] == 17]
    operand = nodes[unary["left"]]
    reject_ir(ir, root, [
        (unary, "integer", 21), (unary, "symbol", operand["symbol"]),
        (unary, "right", operand["id"]), (operand, "type_id", 4), (operand, "coerced_type", 5),
    ])
    missing = "S.Good{S.Limit{True{}, 0n}}"
    rows = "[[7n],[Z.weight(31n)]],[[13n],[Z.mask(32n)]],"
    check_examples(folder, [
        ("[],[],0n", True, missing), (rows + "0n", True, "S.Good{S.Word{7n}}"),
        (rows + "1n", True, f"S.Good{{S.Word{{{(1 << 64) - (1 << 31)}n}}}}"),
        (rows + "2n", True, missing), (rows + "Z.mask(63n)", True, missing),
        (rows + "Z.mask(64n)", True, "S.Good{S.Word{13n}}"),
        (rows + "Nat.sub(Z.mask(64n),1n)", True, f"S.Good{{S.Word{{{(1 << 64) - 1}n}}}}"),
        (rows + "Nat.sub(Z.mask(64n),2n)", True, missing),
        (rows + "1n+Z.weight(63n)", True, missing),
        (rows + "Z.weight(63n)", False, "S.Fault{}"),
    ])
    reject_wasm(folder, record, [
        ("negative dispatch", "20014200530d", "20014200570d"),
        ("negation", "420020017d42017d", "420020017c42017d"),
        ("symbol bias", "7d42017d2103", "7d42007d2103"),
        ("node bound", "42208859450d00427f21020c02", "42208855450d00427f21020c02"),
        ("symbol bound", "42208859450d00427f21020c01", "42208855450d00427f21020c01"),
        ("node sign", "ac21020c01", "ad21020c01"),
        ("symbol sign", "ac21020c00", "ad21020c00"),
    ])
