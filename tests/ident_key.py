"""Short-circuiting, identifier signs and the inlined FNV-1a fallback."""
import json

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    unary, = [v for v in nodes.values() if v["kind"] == 18 and v["integer"] == 22]
    cast = nodes[unary["left"]]
    member = nodes[cast["left"]]
    reject_ir(ir, root, [
        (unary, "integer", 21), (unary, "right", member["id"]), (cast, "type_id", 4),
        (member, "type_id", 5), (member, "symbol", -1),
    ])

    def word(n):
        return f"S.Good{{S.Word{{{n % (1 << 64)}n}}}}"

    def args(lo, hi, offset, kind):
        def literal(n):
            return {0xffffffff: "Z.mask(32n)", 0x7fffffff: "Z.mask(31n)"}.get(n, f"{n}n")

        return f"[120n,97n],[[0n,{literal(lo)},{literal(hi)},{literal(offset)},0n,0n,0n,{kind}n]],0n"

    seed = 0x011c9dc5
    bits = "Nil{}"
    for i in reversed(range(64)):
        bits = f"Con{{{bool(seed & (1 << i))}{{}}, {bits}}}"
    missing = f"S.Good{{S.Flags{{{bits}}}}}"
    check_examples(folder, [
        ("[],[],0n", True, missing), ("[],[[]],Z.mask(64n)", True, missing),
        (args(1, 2, 0, 1), True, word(0x640c292c)),
        (args(1, 2, 7, 0), True, word(0x640c292c)),
        (args(1, 2, 0xffffffff, 1), True, word(0x640c292c)),
        (args(2, 2, 0, 1), True, word(seed)),
        (args(1, 2, 7, 1), True, word(-7)),
        (args(2, 1, 0x7fffffff, 1), True, word(-0x7fffffff)),
        (args(2, 1, 0, 1), False, "S.Fault{}"),
        (args(1, 3, 7, 0), False, "S.Fault{}"),
        (args(0xffffffff, 1, 1, 1), True, word(-1)),
        (args(0xffffffff, 1, 1, 2), False, "S.Fault{}"),
    ])
    reject_wasm(folder, record, [
        ("missing key", "42c5bbf20821", "42c4bbf20821"),
        ("identifier kind", "ad4201520d00", "ad4201510d00"),
        ("positive offset", "41004c0d00", "4100480d00"),
        ("negation", "ac7d21020c01", "ac7c21020c01"),
        ("slice guard", "20052006562006", "200520065a2006"),
        ("hash seed", "41c5bbf2887821", "41c4bbf2887821"),
        ("zero extension", "2009ad2103", "2009ac2103"),
        ("31-bit mask", "42ffffffff0783", "42ffffffff0383"),
    ], goal="enter")
    reject_wasm(folder, record, [
        ("byte xor", "2009200b73", "2009200b72"),
    ], goal="stop")
    reject_wasm(folder, record, [
        ("prime", "41938380086c", "41918380086c"),
    ], goal="step")
