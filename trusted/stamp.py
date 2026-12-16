"""Translate the complete straight-line life_leaf_stamp store under live, in-range inputs."""

from . import access, resize, updates
from .capture import chain, row
from .layout import expect, layout

FORMAT = "gooxedo-stamp-1"
LIBRARIES = updates.LIBRARIES + ("Stamp.bend",)
WASM = True
BODY = """{ l . leaf_stamps [ leaf ] = l . frames [ l . frame ] . activation *
          4294967296 + l . recursion_epoch ; }""".split()


def source(a, root):
    index, start, end = a.bodies[root]
    tokens = a.sources[index].tokens
    expect([t[1] for t in tokens[start:end+1]] == BODY, "unrecognized stamp body")
    nodes = a.nodes
    fn = row(nodes, root)
    params = list(chain(nodes, fn["first"]))
    expect(fn["left"] == -1 and len(params) == 2 and params[1]["type_id"] == 5, "wrong stamp signature")
    ref = row(a.types, params[0]["type_id"])
    expect(ref["kind"] == 7 and ref["flags"] == 0 and
           ref["element"] == a.records["Lifetimes"]["type_id"], "wrong stamp receiver")

    def get(i, pos, kind, op=None):
        n = row(nodes, i)
        expect(a.position(n, index) == start + pos and n["kind"] == kind and
               n["coerced_type"] == n["next"] == -1 and (op is None or n["integer"] == op),
               f"wrong stamp expression at {pos}")
        return n

    layouts = access.records(a)

    def place(n, offset):
        found = access.spine(a, n)
        expect(found and found[0]["id"] == params[0]["symbol"] and n["type_id"] == 5 and
               a.position(found[1][0], index) == start + offset, "wrong stamp path")
        key, _ = access.project(a, layouts, *found)
        return tuple(access.shape(key[2]))

    stmt = get(get(fn["right"], 0, 11)["first"], 7, 36, 36)
    target = get(stmt["left"], 4, 22)
    leaf = get(target["right"], 5, 17)
    expect(leaf["type_id"] == 5 and leaf["symbol"] == params[1]["symbol"], "wrong stamp index")
    updates.assignment(a, layouts, stmt, *access.spine(a, target))
    plus = get(stmt["right"], 20, 19, 21)
    mul = get(plus["left"], 18, 19, 23)
    scale = get(mul["right"], 19, 12, 1 << 32)
    expect(plus["type_id"] == mul["type_id"] == scale["type_id"] == 5, "wrong stamp arithmetic")
    activation = get(mul["left"], 17, 21)
    frame = get(get(activation["left"], 11, 22)["right"], 14, 21)
    epoch = get(plus["right"], 23, 21)
    return layouts[ref["element"]]["size"], [
        place(target, 1), place(frame, 12), place(activation, 8), place(epoch, 21)]


def machine(binary, index, size):
    # With no active relocation list Resolve is the identity. Both header
    # flags are zero and both indices are in range, excluding the other calls.
    m = resize.Machine(binary, index)
    expect(m.info["local_groups"] == [[2, "i32"], [2, "i64"]], "wrong stamp locals")

    def field():
        m.match(f"Get:0 I32:{size} Resolve")
        off = m.next("I32")
        expect(0 <= off < size, "bad stamp offset")
        m.match("Add32")
        return ("Member", off)

    def header(local):
        name = field()
        m.match(f"""I32:24 Resolve I32:24 Resolve Tee:{local} Load32:20 Eqz32 If:126
                    Get:{local} Load64:0 Else Get:{local} I32:* Call:* End Set:4""")
        return name

    def bounds(op, local):
        m.match(f"""{op}:{local} Get:4 I64:32 Shr64 Ge64 If:64 I32:* Call:* Unreachable End
                    Get:4 Wrap64 Get:{local} Wrap64""")

    m.match("Block:64")
    stamps = header(2)
    bounds("Get", 1)
    m.match("I32:3 Shl32 Add32 Set:2")
    frames = header(3)
    current = field()
    m.match("I32:8 Resolve I32:8 Resolve Load64:0")
    bounds("Tee", 5)
    stride = m.next("I32")
    expect(0 < stride <= 4096, "bad frame stride")
    m.match(f"Mul32 Add32 I32:{stride} Resolve")
    off = m.next("I32")
    expect(0 <= off <= stride-8, "bad activation offset")
    m.match("Add32 I32:8 Resolve I32:8 Resolve Load64:0 I64:4294967296 Mul64")
    epoch = field()
    m.match("""I32:8 Resolve I32:8 Resolve Load64:0 Add64 Set:4
               Get:2 I32:8 Resolve Get:4 Store64:0 End End""")
    expect(m.i == len(m.code), "trailing stamp instructions")
    word = ("Scalar", 8)
    return m.info, [(stamps, ("Growing", 8, -1), word), (current, word),
                    (frames, ("Growing", stride, -1), ("Member", off), word), (epoch, word)]


def collect(a, wasm, report):
    roots = [i for i, f in a.functions.items() if f[0] == "life_leaf_stamp"]
    expect(len(roots) == 1, "expected one life_leaf_stamp")
    root, = roots
    size, src = source(a, root)
    info, dst = machine(layout(wasm), report["wasm"]["functions"][root]["index"], size)
    expect(src == dst, "stamp source and Wasm paths differ")
    a.counts["stamp_paths"] = len(src)
    return dict(root=root, size=size, body=info, wasm_sha256=report["wasm_sha256"],
                shapes=list(zip(src, dst)))


def path_proofs(shapes, stores, extra=()):
    lines = ["import Base", "import ./Access.bend as A", "import ./Stamp.bend as S", *extra, ""]
    for i, (src, dst) in enumerate(shapes):
        op = "Store" if i in stores else "Load"
        lines.extend([f"def source{i}() -> A.Place:", "  " + access.quote(src),
                      f"def target{i}() -> A.Place:", "  " + access.quote(dst),
                      f"def check{i}() -> S.{op}(source{i}(),target{i}()):", f"  S.{op.lower()}(source{i}())", ""])
    return lines


def proofs(shapes):
    return "\n".join(path_proofs(shapes, {0}))


def audit_paths(shapes, lines, stores, name):
    positions = {line: i for i, line in enumerate(lines) if line.startswith(("source", "target", "check"))}
    for i, pair in enumerate(shapes):
        op = "Store" if i in stores else "Load"
        for label, place in zip(("source", "target"), pair, strict=True):
            j = positions.get(f"{label}{i} : Access_3a_Place =")
            expect(j is not None and j+1 < len(lines) and lines[j+1] == access.kernel_term(place),
                   f"wrong {name} {label} path {i}")
        expect(f"check{i} : (Stamp_3a_{op} +source{i} +target{i}) =" in positions, f"wrong {name} proof")


def audit(shapes, proof):
    expect(len(shapes) == 4, "incomplete stamp paths")
    audit_paths(shapes, proof.read_text().splitlines(), {0}, "stamp")
