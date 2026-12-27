"""Exercise the page table writers of the worker maps and reject changed bodies."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys

from trusted import capture, kernel, layout, syntax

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


def check_pair(folder, record):
    """The direct helper takes two references of the same type, with independent storage."""
    ir, root, original = checked_rows(folder)
    assert original.resized == [1, 2] and not original.evidence.get("inlined")
    assert set(record["claims"]) == {"stored", "others"} and "partial" not in record
    assert {"satisfiable", "total", "execution"} <= record["checks"].keys()
    assert any("two exclusive 24-byte array headers" in a for a in record["assumptions"])
    # The two headers share a logical layout. Neither the header nor
    # its data pointer can be taken from the other argument.
    proof = (folder / "Proof.bendtt").read_text()
    archived = json.loads((folder / "capture.json").read_bytes())
    args = record["signature"], archived, record["function"], record["wasm"]
    kernel.audit_inputs(proof, *args)
    for slot, old, new in (("Mutable", "x5", "x4"), ("Rows", "x7", "x6")):
        text = f"(.Wasm_3a_{slot}, ("
        altered = proof.replace(text + old + ",", text + new + ",")
        try:
            kernel.audit_inputs(altered, *args)
        except ValueError as exc:
            assert "unexpected Target.inputs" in str(exc), exc
        else:
            raise AssertionError(f"accepted the wrong address for {slot}")
    nodes = ir["nodes"]
    directory = nodes[nodes[root]["first"]]
    pool = nodes[directory["next"]]
    key = nodes[pool["next"]]
    value = nodes[key["next"]]
    resize, = [n for n in nodes.values() if n["kind"] == 20 and nodes[n["first"]]["next"] >= 0]
    dest = nodes[resize["first"]]
    length = nodes[dest["next"]]
    fill = nodes[length["next"]]
    stores = [n for n in nodes.values() if n["kind"] == 36]
    first, last = sorted((nodes[n["left"]] for n in stores if nodes[n["left"]]["kind"] == 22),
                         key=lambda n: n["id"])
    left, right = [nodes[nodes[index["left"]]["left"]] for index in (first, last)]
    reject_ir(ir, root, [
        (pool, "symbol", directory["symbol"]), (pool, "type_id", key["type_id"]),
        (value, "right", fill["left"]), (left, "symbol", pool["symbol"]),
        (nodes[first["left"]], "integer", 22), (resize, "symbol", -1),
        (length, "next", -1), (nodes[fill["left"]], "integer", 2),
        *((n, "integer", 38) for n in stores),
    ])
    sources = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(original.evidence, original.checked_rows, sources)
    # Both are otherwise valid updates. The unchanged source cannot authorize
    # a resize or the final store through a different argument.
    for node in dest, right:
        assert node["symbol"] == pool["symbol"]
        node["symbol"] = directory["symbol"]
        try:
            changed = capture.capture_root(ir, root)
            assert changed.modules()["Capture.bend"] != original.modules()["Capture.bend"]
            try:
                syntax.check_syntax(changed.evidence, changed.checked_rows, sources)
            except ValueError as exc:
                assert "resolves to a different binding" in str(exc), exc
            else:
                raise AssertionError("accepted a different array for the same source")
        finally:
            node["symbol"] = pool["symbol"]
    # Also recheck the set of writable headers independently of their
    # shared type. An assignment to the wrong parameter leaves dir unused.
    left["symbol"] = pool["symbol"]
    try:
        changed = {**original.evidence, "nodes": [nodes[n["id"]] for n in original.evidence["nodes"]]}
        try:
            kernel.projected_fields(changed, original.projected)
        except ValueError as exc:
            assert "inconsistent growing array argument" in str(exc), exc
        else:
            raise AssertionError("one array's store counted for both")
    finally:
        left["symbol"] = directory["symbol"]

    # Crossing the end of the first header could read the second one in
    # the model, even though their actual addresses need not be adjacent.
    data = (folder / "Module.wasm").read_bytes()
    target, functions = record["wasm"], original.evidence["functions"]
    start, end = target["instruction_offset"], target["end_offset"]
    body = data[start:end]
    layout.audit_layout(data, target, functions)
    for old, new in (("28021445047e20072903000520074194", "28021845047e20072903000520074194"),
                     ("2007200a360204", "2007200a360218")):
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert body.count(before) == 1
        try:
            layout.audit_layout(data[:start] + body.replace(before, after) + data[end:], target, functions)
        except ValueError as exc:
            assert "a load or a store leaves its record" in str(exc), exc
        else:
            raise AssertionError("accepted a load or store outside an array header")


def check(folder):
    # A new page is a term with 1024 nested rows.
    previous = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(previous, 100_000))
        check_pages(folder)
    finally:
        sys.setrecursionlimit(previous)


def check_pages(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    direct = record["function"] == "life_paged_set"
    if direct:
        check_pair(folder, record)
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        fields = (1, 2)
    else:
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
    if direct:
        reject_wasm(folder, record, [
            ("page number", "2002420a87", "2002420b87"),
            ("slot number", "200242ff0783", "200242ff0683"),
            ("page size", "4280087c", "4281087c"),
            ("fill", "8a18000b427f", "8a18000b427e"),
            ("new length", "2007200a360204", "20072009360204"),
            ("fill cursor", "200c200e3602", "200c200d3602"),
            ("wrong array to resize", "2001411810fd172107", "2000411810fd172107"),
            ("page load index", "2005a72004a74102746a", "2005a72005a74102746a"),
            ("page store value", "2005a721082007", "2004a721082007"),
            ("slot destination", "2004a72005a74102746a", "2004a72004a74102746a"),
            ("slot value", "2003a721082007", "2002a721082007"),
        ], "machine")
        return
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
        list(pool_of_two.map(lambda part: reject_wasm(folder, record, part, "machine"),
                             (cases[::2], cases[1::2])))


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
