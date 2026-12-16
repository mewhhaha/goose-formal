"""Recognize the four ordered loads and stores in life_summary_seen."""
from . import access, resize, stamp, syntax, updates
from .capture import chain, row
from .layout import expect, layout
from .kernel import nat

FORMAT = "gooxedo-summary-1"
LIBRARIES = stamp.LIBRARIES + ("Loan.bend", "Summary.bend")
WASM = True
FIELDS = ("places", "refs", "contents", "place")


def source(a, root):
    index, start, end = a.bodies[root]
    tokens = a.sources[index].tokens
    fn = row(a.nodes, root)
    params = list(chain(a.nodes, fn["first"]))
    expect(fn["left"] == -1 and len(params) == 3 and params[1]["type_id"] == 5,
           "wrong summary signature")
    layouts = access.records(a)
    for param, record, flags in ((params[0], "Lifetimes", 0), (params[2], "LifeEffect", 4)):
        ref = row(a.types, param["type_id"])
        expect(ref["kind"] == 7 and ref["flags"] == flags and ref["element"] == a.records[record]["type_id"],
               "wrong summary borrow")

    def place(node, param, offset):
        found = access.spine(a, node)
        expect(found and found[0]["id"] == params[param]["symbol"] and node["type_id"] == 4 and
               a.position(found[1][0], index) == offset, "wrong summary place")
        key, _ = access.project(a, layouts, *found)
        return tuple(access.shape(key[2]))

    statements = list(chain(a.nodes, a.nodes[fn["right"]]["first"]))
    paths = []
    pos = start + 1
    for stmt, field in zip(statements, FIELDS, strict=True):
        value = "effect." if field == "places" else "effect.value."
        text = f"l.summaries[index].{field} = {value}{field} as i32;"
        expected = [t for _, t in syntax.tokenize(text.encode()) if t]
        expect([t for _, t in tokens[pos:pos+len(expected)]] == expected, "wrong summary statement")
        target = row(a.nodes, stmt["left"])
        cast = row(a.nodes, stmt["right"])
        arg = row(a.nodes, cast["left"])
        expect(stmt["kind"] == 36 and stmt["integer"] == 36 and cast["kind"] == 45 and
               cast["type_id"] == 4 and cast["coerced_type"] == -1 and
               a.position(cast, index) == pos + len(expected) - 3 and
               a.position(arg, index) == pos + len(expected) - 4, "wrong summary conversion")
        base = row(a.nodes, target["left"])
        subscript = row(a.nodes, base["right"])
        expect(base["kind"] == 22 and subscript["kind"] == 17 and
               subscript["symbol"] == params[1]["symbol"] and a.position(subscript, index) == pos+4,
               "wrong summary index")
        dst = place(target, 0, pos)
        updates.assignment(a, layouts, stmt, *access.spine(a, target))
        paths.extend([dst, place(arg, 2, pos+9)])
        pos += len(expected)
    expect(pos == end, "trailing summary statements")
    sizes = [layouts[a.records[name]["type_id"]]["size"] for name in ("Lifetimes", "LifeEffect", "LifeValue")]
    return sizes, paths


def machine(binary, index, sizes):
    m = resize.Machine(binary, index, b"\x7f\x7e\x7f")
    groups = m.info["local_groups"]
    expect(groups in ([[2, "i32"], [1, "i64"]], [[2, "i32"], [2, "i64"]]), "wrong summary locals")
    state, effect, value = sizes
    m.match("Block:64")
    paths = []
    scalar = ("Scalar", 4)
    for i in range(4):
        m.match(f"Get:0 I32:{state} Resolve")
        array = m.next("I32")
        m.match("""Add32 I32:24 Resolve I32:24 Resolve Tee:3 Load32:20 Eqz32 If:126
                   Get:3 Load64:0 Else Get:3 I32:* Call:* End Set:5 Get:1""")
        if not i or groups[1][0] == 1:
            m.match("Get:5 I64:32 Shr64 Ge64 If:64 I32:* Call:* Unreachable End Get:5 Wrap64 Get:1")
        else:
            # The first check dominates these uses. Same array and
            # index, under the contract excluding stores into the header.
            expect(array == paths[0][0][1], "reused bounds check on another table")
            m.match("Set:6 Get:5 Wrap64 Get:6")
        m.match("Wrap64")
        stride = m.next("I32")
        m.match(f"Mul32 Add32 I32:{stride} Resolve")
        dst = m.next("I32")
        paths.append((("Member", array), ("Growing", stride, -1), ("Member", dst), scalar))
        m.match(f"Add32 I32:4 Resolve Set:3 Get:2 I32:{effect} Resolve")
        fields = []
        if i:
            fields.append(("Member", m.next("I32")))
            m.match(f"Add32 I32:{value} Resolve I32:{value} Resolve")
        fields.append(("Member", m.next("I32")))
        paths.append((*fields, scalar))
        m.match("""Add32 I32:4 Resolve I32:4 Resolve Load32:0 Set:4
                   Get:3 I32:4 Resolve Get:4 Store32:0""")
    m.match("End End")
    expect(m.i == len(m.code), "trailing summary instructions")
    return m.info, paths


def collect(a, wasm, report):
    roots = [r for r, f in a.functions.items() if f[0] == "life_summary_seen"]
    expect(len(roots) == 1, "expected one life_summary_seen")
    root, = roots
    sizes, src = source(a, root)
    info, dst = machine(layout(wasm), report["wasm"]["functions"][root]["index"], sizes)
    expect(src == dst, "summary source and Wasm paths differ")
    a.counts["summary_paths"] = len(src)
    return dict(root=root, sizes=sizes, body=info, wasm_sha256=report["wasm_sha256"],
                shapes=list(zip(src, dst)))


def offsets(shapes):
    slots = [target[-2][1] for _, target in shapes[::2]]
    return [s - slots[0] for s in slots[1:]]


def proofs(shapes):
    lines = stamp.path_proofs(shapes, {0, 2, 4, 6}, ("import ./Summary.bend as Q",))
    args = ",".join(f"{n}n" for n in offsets(shapes))
    lines.extend([f"def combined() -> Q.Four({args}):", "  Q.update()", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = proof.read_text().splitlines()
    expect(len(shapes) == 8, "incomplete summary")
    stamp.audit_paths(shapes, lines, {0, 2, 4, 6}, "summary")
    args = " ".join("+" + nat(n) for n in offsets(shapes))
    expect(f"combined : (Summary_3a_Four {args}) =" in lines, "wrong combined store offsets")
