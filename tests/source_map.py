"""Exercise the growing worker root map and reject changed bodies."""
import json
from pathlib import Path

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm


MINUS = (1 << 32) - 1


def table(xs):
    rows = "Nil{}"
    for x in reversed(xs):
        rows = f"Con{{Con{{{x}n, Nil{{}}}}, {rows}}}"
    return f"S.Good{{S.Field{{3n, S.Table{{{rows}}}, S.EmptyRecord{{}}}}}}"


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    [resize] = [n for n in nodes.values() if n["kind"] == 20 and nodes[n["first"]]["next"] >= 0]
    length = nodes[nodes[resize["first"]]["next"]]
    changes = [(nodes[length["next"]], "integer", 21), (resize, "third", root)]
    changes += [(n, "integer", 38) for n in nodes.values() if n["kind"] == 36]
    reject_ir(ir, root, changes)
    # A two-argument resize is a different procedure without the -1 fill.
    reject_stale_source(folder, ir, root, original, [(length, "next", -1)])

    old = "[[5n],[6n]],"
    check_examples(folder, [
        ("[],0n,0n", True, table([0])),
        (old + "0n,9n", True, table([9, 6])),
        (old + "2n,9n", True, table([5, 6, 9])),
        # Skipped worker roots get no source root.
        (old + "4n,9n", True, table([5, 6, MINUS, MINUS, 9])),
        (old + "1n,Z.mask(64n)", True, table([5, MINUS])),
        (old + "Z.mask(64n),9n", False, "S.Fault{}"),
        (old + "0n,Z.weight(31n)", False, "S.Fault{}"),
        # The new length may not wrap to a small one.
        (old + "Z.mask(32n),9n", False, "S.Fault{}"),
    ], model=True)
    reject_wasm(folder, record, [
        ("bounds test", "200157450d", "200155450d"),
        ("new length", "200142017c", "200142027c"),
        ("fill", "8a18000b427f", "8a18000b427e"),
        ("row count", "200320063602042003410410fc17", "200320053602042003410410fc17"),
        ("cursor", "2008200a3602", "200820093602"),
        ("slot width", "200ea72001a74102746a", "200ea72001a74103746a"),
        ("destination slot", "200ea72001a74102746a", "200ea7200ea74102746a"),
        ("stored value", "2002a72104", "2001a72104"),
    ])


if __name__ == "__main__":
    import sys
    check(Path(sys.argv[1]).resolve())
