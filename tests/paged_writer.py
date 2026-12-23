"""Exercise the page table writers of the worker maps and reject changed bodies."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


MINUS = (1 << 32) - 1
# Fields of the directory and the pool, and a change that makes the pool
# reference point at the other map.
MAPS = {
    "life_par_sr_set": ((1, 2), ("41306a411810fd", "41186a411810fd")),
    "life_par_ss_set": ((4, 5), ("41f8006a411810fd", "41e0006a411810fd")),
}


def rows(xs):
    head = "Nil{}"
    for x in reversed(xs):
        head = f"Con{{Con{{{x}n, Nil{{}}}}, {head}}}"
    return head


def tables(fields, directory, pool):
    first, second = fields
    return (f"S.Good{{S.Field{{{first}n, S.Table{{{rows(directory)}}}, "
            f"S.Field{{{second}n, S.Table{{{rows(pool)}}}, S.EmptyRecord{{}}}}}}}}")


def fresh(slot, value):
    cells = [MINUS] * 1024
    cells[slot] = value
    return cells


def check_source(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    [helper] = original.evidence["inlined"]
    call = nodes[helper["call"]]
    directory = nodes[call["first"]]
    pool = nodes[directory["next"]]
    key = nodes[pool["next"]]
    value = nodes[key["next"]]
    changes = [
        (nodes[pool["left"]], "symbol", nodes[directory["left"]]["symbol"]),
        (directory, "integer", 23), (pool, "integer", 23),
        (value, "next", key["id"]), (key, "next", -1), (value, "type_id", 4),
        (call, "third", root), (call, "symbol", nodes[root]["symbol"]),
    ]
    body = [n for i, n in nodes.items() if i >= helper["root"] and i < root]
    [resize] = [n for n in body if n["kind"] == 20 and nodes[n["first"]]["next"] >= 0]
    receiver = nodes[resize["first"]]
    length = nodes[receiver["next"]]
    changes += [(receiver, "symbol", nodes[helper["root"]]["symbol"]), (length, "next", -1),
                (nodes[length["next"]], "integer", 21), (resize, "symbol", call["symbol"])]
    changes += [(store, "integer", 38) for store in body if store["kind"] == 36]
    reject_ir(ir, root, changes)


def check(folder):
    # A new page is a term with 1024 nested rows.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100_000))
    record = json.loads((folder / "receipt.json").read_bytes())
    fields, pool = MAPS[record["function"]]
    check_source(folder)

    old = "[[Z.mask(32n)],[1n]],[[5n],[6n],[7n]],"
    page = "[[0n],[1n]],[[5n],[6n],[7n]],"
    check_examples(folder, [
        (page + "0n,9n", True, tables(fields, [0, 1], [9, 6, 7])),
        # Page 1 starts at slot 1. Its number and slot are both used.
        (page + "1025n,9n", True, tables(fields, [0, 1], [5, 6, 9])),
        (page + "0n,Z.mask(64n)", True, tables(fields, [0, 1], [MINUS, 6, 7])),
        # A page is opened at the old end of the pool and filled with -1.
        (old + "2n,9n", True, tables(fields, [3, 1], [5, 6, 7, *fresh(2, 9)])),
        ("[[Z.mask(32n)]],[],1023n,0n", True, tables(fields, [0], fresh(1023, 0))),
        # Neither a missing directory entry nor a slot past the pool is stored.
        (page + "2048n,9n", False, "S.Fault{}"),
        (page + "1026n,9n", False, "S.Fault{}"),
        (page + "Z.mask(64n),9n", False, "S.Fault{}"),
        (page + "0n,Z.weight(31n)", False, "S.Fault{}"),
    ], model=True, fuel=100_000_000)
    cases = [
        ("page number", "200f420a87", "200f420b87"),
        ("slot number", "200f42ff0783", "200f42ff0683"),
        ("page size", "4280087c", "4281087c"),
        ("fill", "8a18000b427f", "8a18000b427e"),
        ("new length", "200320073602042003410410fc17", "200320063602042003410410fc17"),
        ("fill cursor", "2009200b3602", "2009200a3602"),
        ("stale page", "2003410410fd1720053602002004", "2003410410fd1720043602002004"),
        ("destination slot", "2011a7200fa74102746a", "2011a72011a74102746a"),
        ("slot width", "2011a7200fa74102746a", "2011a7200fa74103746a"),
        ("pool field", *pool),
        # The directory is only assigned, never enlarged.
        ("page load width", "2012a72011a74102746a", "2012a72011a74103746a"),
        ("page load index", "2012a72011a74102746a", "2012a72012a74102746a"),
        ("page load offset", "410410fd17280200ac", "410410fd17280204ac"),
        ("page load sign", "280200ac2112", "280200ad2112"),
        ("page store index", "2013a72011a74102746a", "2013a72010a74102746a"),
        ("page store offset", "2003410410fd1720053602002004", "2003410410fd1720053602042004"),
        ("page store value", "2012a721052003", "2011a721052003"),
        ("page store field", "2005360200200441", "2005360208200441"),
    ]
    # Every case starts its own elaboration and kernel run.
    with ThreadPoolExecutor(2) as pool_of_two:
        list(pool_of_two.map(lambda part: reject_wasm(folder, record, part, "machine", isolated=True),
                             (cases[::2], cases[1::2])))


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
