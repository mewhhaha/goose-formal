"""Exercise both growing head tables of check_root_index and reject changed bodies."""
import json

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


MINUS = (1 << 32) - 1


def heads(nodes, symbols):
    def rows(xs):
        head = "Nil{}"
        for x in reversed(xs):
            head = f"Con{{Con{{{x}n, Nil{{}}}}, {head}}}"
        return head
    return (f"S.Good{{S.Field{{11n, S.Table{{{rows(nodes)}}}, "
            f"S.Field{{12n, S.Table{{{rows(symbols)}}}, S.EmptyRecord{{}}}}}}}}")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    changes = []
    resizes = [n for n in nodes.values() if n["kind"] == 20 and nodes[n["first"]]["next"] >= 0]
    assert len(resizes) == 2
    for call in resizes:
        header = nodes[call["first"]]
        target = nodes[header["next"]]
        fill = nodes[target["next"]]
        one = nodes[fill["left"]]
        changes += [(call, "third", root), (header, "symbol", call["symbol"]), (target, "type_id", 4),
                    (fill, "integer", 21), (fill, "kind", 12), (one, "integer", 2), (fill, "next", one["id"])]
    for store in (n for n in nodes.values() if n["kind"] == 36):
        changes += [(store, "integer", 38), (nodes[store["left"]], "type_id", 5)]
    reject_ir(ir, root, changes)

    old = "[[5n],[6n]],[[7n]],"
    negative = "Nat.sub(Z.mask(64n),{}n)".format
    check_examples(folder, [
        ("[],[],0n,0n", True, heads([0], [])),
        (old + "1n,9n", True, heads([5, 9], [7])),
        (old + "2n,9n", True, heads([5, 6, 9], [7])),
        (old + "4n,9n", True, heads([5, 6, MINUS, MINUS, 9], [7])),
        (old + "Z.mask(64n),9n", True, heads([5, 6], [9])),
        (old + negative(2) + ",9n", True, heads([5, 6], [7, MINUS, 9])),
        # A negative root keeps its low 32 bits. A wider one is refused.
        (old + "0n,Z.mask(64n)", True, heads([MINUS, 6], [7])),
        (old + "0n,Z.weight(31n)", False, "S.Fault{}"),
        # Neither a u32 length nor the signed negation may wrap.
        (old + "Z.mask(32n),9n", False, "S.Fault{}"),
        (old + "Nat.sub(Z.mask(64n),Z.mask(32n)),9n", False, "S.Fault{}"),
    ])
    reject_wasm(folder, record, [
        ("key sign", "20014200530d", "20014200570d"),
        ("symbol bias", "42017d210e0240", "42007d210e0240"),
        ("node length", "42017c220e", "42027c220e"),
        ("symbol length", "42017c220f", "42027c220f"),
        ("node fill", "8607108a18000b427f", "8607108a18000b427e"),
        ("symbol fill", "8a07108a18000b427f", "8a07108a18000b427e"),
        ("node count", "200320063602042003410410fc1702402003280214450d00200320064186",
         "200320053602042003410410fc1702402003280214450d00200320064186"),
        ("symbol count", "200320063602042003410410fc1702402003280214450d0020032006418a",
         "200320053602042003410410fc1702402003280214450d0020032006418a"),
        ("node cursor", "2008200a36020005200520066bad42047e210e", "2008200936020005200520066bad42047e210e"),
        ("symbol cursor", "2008200a36020005200520066bad42047e210f", "2008200936020005200520066bad42047e210f"),
        ("node slot", "200ea72001a7410274", "200ea72001a7410374"),
        ("symbol table", "bc016a411810fd17411810fd172103200e", "a4016a411810fd17411810fd172103200e"),
    ], isolated=True)


if __name__ == "__main__":
    import sys
    from pathlib import Path
    check(Path(sys.argv[1]).resolve())
