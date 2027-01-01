"""Writers that borrow one byte buffer beside a read-only table."""
import copy
import json
from pathlib import Path
import subprocess
import sys

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MINUS_ONE, outcome, rows
from trusted import capture, contracts, kernel, layout


CHANGES = {
    "cc_export_c_type": [
        ("void test", "2903004201520d00", "2903004202520d00"),
        ("unsigned mask", "290300420183420051", "290300420283420051"),
        ("width source", "41106a410810fd17410810fd17290300109514", "41286a410810fd17410810fd17290300109514"),
        ("float width", "2903004220520d00", "2903004221520d00"),
        ("return flag", "200341ff01712105", "200441ff01712105"),
        ("header flag", "200441ff01712106", "200341ff01712106"),
        ("const mask", "290300420483420051", "290300420283420051"),
        ("other type index", "2005200e109514", "20054200109514"),
    ],
    "cc_param": [
        ("index test", "20062007520d00", "20062007510d00"),
        ("symbol offset", "41346a410410fd17", "41206a410410fd17"),
        ("unsigned symbol", "280200ac2104200c", "280200ad2104200c"),
        ("skip an ordinal", "200642017c2106", "200642027c2106"),
        ("missing parameter", "427f2104200c", "42002104200c"),
    ],
}
PREFIX = b"\x00s"
REPLY = b"\x90\x00\x85"
EMPTY = atom("EmptyRecord")


def buffer(prefix, suffix=b""):
    return atom("Buffer", rows(*prefix), rows(*suffix))


def answer(lead, number):
    # A conspicuous non-decimal response distinguishes a correct call
    # (including the incoming prefix) from both a miss and an inline append.
    key = pair(buffer(PREFIX + lead), pair(number, EMPTY))
    return pair(pair(key, buffer(REPLY)), EMPTY)


def exports():
    def case(kind, text, *, width=32, flags=0, result=False, header=False,
             lead=None, number=None, index=1):
        row = [0] * 29
        row[0], row[2], row[5] = kind, width, flags
        known, out = EMPTY, buffer(PREFIX, text)
        if lead is not None:
            known = answer(lead, atom("Word", number & MINUS_ONE))
            out = buffer(REPLY, text)
        args = (table([0] * 29, row), rows(*PREFIX), index & MINUS_ONE,
                wrap(str(result)), wrap(str(header)), known)
        return args, out if index == 1 else None

    yield case(1, b"void")
    yield case(2, b"uint8_t")
    for width in (-1, 0, 1, 32, 127, 1 << 56):
        yield case(3, b"_t", width=width, lead=b"int", number=width)
        yield case(3, b"_t", width=width, flags=1, lead=b"uint", number=width)
    yield case(4, b"float")
    yield case(4, b"double", width=64)
    yield case(6, b"GForeignSlice")
    yield case(6, b"gs_slice", header=True)
    for header in (False, True):
        yield case(6, b"const uint8_t *", result=True, header=header)
    yield case(7, b"const void *", flags=4)
    yield case(7, b"void *", flags=1)
    for kind in (0, 5, 8, 1 << 63):
        yield case(kind, b"", lead=b"g_t", number=1)
    for index in (-1, 2, 1 << 32):
        yield case(1, b"", index=index)


def parameters():
    def node(first=-1, next_id=-1, symbol=0):
        row = [0] * 14
        row[4], row[6], row[11] = (n & 0xFFFFFFFF for n in (first, next_id, symbol))
        return row

    def case(nodes, index, expect=None, *, valid=True, function=0):
        number = atom("Limit", wrap("True"), 0) if expect is None else atom("Word", expect & MINUS_ONE)
        known = answer(b"g_s", number)
        args = (table(*nodes), rows(*PREFIX), function & MINUS_ONE, index & MINUS_ONE, known)
        return args, buffer(REPLY) if valid else None

    yield case([node()], 0)
    # The witness takes the empty walk at the signed 32-bit minimum.
    # A cyclic successor cannot be observed when the first link is negative.
    yield case([node(-(1 << 31), next_id=0)], 0)
    for symbol in (-2147483648, -1, 0, 2147483647):
        nodes = [node(2), node(symbol=symbol), node(next_id=1, symbol=17)]
        yield case(nodes, 0, 17)
        yield case(nodes, 1, symbol)
        for missing in (-1, 2, 1 << 32):
            yield case(nodes, missing)
    for function in (-1, 1, 1 << 32):
        yield case([node()], 0, function=function, valid=False)
    yield case([node(1)], 0, valid=False)
    yield case([node(1), node(next_id=1)], 2, valid=False)


def examples(book, name):
    """Check each precondition and the captured result for valid inputs."""
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 40000))
        cases = parameters if name == "cc_param" else exports
        for count, (args, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == (expected is not None), (count, good.pretty())
            if expected is not None:
                got = outcome(book, args, "Capture_3a_tree")
                want = book.quote(atom("Good", expected))
                assert got == want, (count, got.pretty(), want.pretty())
        print("Checked", count, "entries and exact output buffers for", name)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def audited(folder, record, text):
    """Keep the caller's slot, reservation, limits and execution theorem linked."""
    actual = json.loads((folder / "capture.json").read_bytes())
    rules = contracts.read_contracts(folder / "contracts.json", actual)
    module = (folder / "Module.wasm").read_bytes()
    name = record["function"]

    def audit(change=lambda s, r: None):
        source, receipt = copy.deepcopy(actual), copy.deepcopy(record)
        change(source, receipt)
        signature, target = receipt["signature"], receipt["wasm"]
        kernel.audit_inputs(text, signature, source, name, target)
        layout.audit_layout(module, target, source["functions"])
        kernel.audit_scratch(text, target["scratch_bytes"])
        for entry in target["callees"]:
            if "known" in entry:
                kernel.audit_known_code(text, source, entry)
        limits = capture.query_loops(source["functions"])
        return kernel.exact_checks(text, signature, target, rules, None, limits=limits)

    def needs(receipt):
        return next(c["known"] for c in receipt["wasm"]["callees"] if "known" in c)

    def writer(source):
        return next(f for f in source["functions"] if "known" in f)

    runner = "Wasm_3a_print__looped" if name == "cc_param" else "Wasm_3a_print__run"
    assert runner in audit()["execution"]
    assert needs(record)["room"] == 20 and needs(record)["stack"] == 72
    changes = {
        "another output": lambda s, r: s["functions"][0]["writer"].update(position=0),
        "different signature": lambda s, r: r["signature"]["writer"].update(position=0),
        "alias the buffer": lambda s, r: writer(s)["params"].__setitem__(1, writer(s)["params"][0]),
        "inline scratch": lambda s, r: s["functions"][0]["writer"].update(frames=True),
        "a shorter output": lambda s, r: r["wasm"].update(spare_bytes=r["wasm"]["spare_bytes"] - 1),
        "a smaller frame": lambda s, r: r["wasm"].update(scratch_bytes=64),
        "short callee reservation": lambda s, r: needs(r).update(room=19),
        "short callee frame": lambda s, r: needs(r).update(stack=64),
        "no literal": lambda s, r: r["wasm"]["static_views"].pop(),
    }
    if name == "cc_param":
        changes["unbounded query"] = lambda s, r: s["functions"][0].pop("loops")
        changes["missing traversal"] = lambda s, r: s["functions"][0].pop("traversal")
        changes["not a traversal flag"] = lambda s, r: s["functions"][0].update(traversal=1)
        changes["writer instead of query"] = lambda s, r: s["functions"][0]["loops"][0].update(callee=writer(s)["root"])
        changes["loop in the writer"] = lambda s, r: writer(s).update(loops=[])
        changes["second loop runner"] = lambda s, r: writer(s).update(revision=0)
        changes["no copied loop"] = lambda s, r: r["wasm"]["loops"].update(copied=[])
    else:
        changes["unexpected traversal"] = lambda s, r: s["functions"][0].update(traversal=True)
    for label, change in changes.items():
        try:
            audit(change)
        except ValueError:
            continue
        raise AssertionError(f"accepted {label}")
    print(f"Rejected {len(changes)} changes to the writer and its caller")


def check(folder):
    folder = Path(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    name, target = record["function"], record["wasm"]
    examples(ClosedBook(proof), name)
    audited(folder, record, proof)
    reject_body_uses(folder, 8 if name == "cc_param" else 76)
    data = (folder / "Module.wasm").read_bytes()
    index, start = target["function_index"], target["instruction_offset"]
    body = data[start:target["end_offset"]]
    edits = []
    for label, old, new in CHANGES[name]:
        assert body.count(bytes.fromhex(old)) == 1, label
        edits.append((label, body.index(bytes.fromhex(old)), new))
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), name, str(index), str(start), json.dumps(edits)],
                   input=data, check=True)
    if name == "cc_param":
        reject_wasm(folder, record, CHANGES[name], goal="runs*")
    else:
        # Each copy of this split body includes its two expanded byte
        # lists. Keep only the original and a single variant in memory.
        for change in CHANGES[name]:
            reject_wasm(folder, record, [change])


if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
