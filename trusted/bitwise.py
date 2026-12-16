"""Finite conjunction, disjunction, XOR and complement on checked integer operands."""
from . import conversion
from .capture import TYPES, row
from .frontend import require
from .kernel import nat

FORMAT = "gooxedo-bitwise-1"
LIBRARIES = ("Signed.bend", "Bits.bend", "Semantics.bend", "Goose.bend", "Refine.bend",
             "Bounds.bend", "Slices.bend", "Mask.bend", "Bitwise.bend")
OPS = {(18, 48): "~", (19, 49): "&", (19, 50): "|", (19, 51): "^",
       (36, 31): "&=", (36, 32): "|=", (36, 33): "^="}
NAMES = {"~": "Invert", "&": "Both", "|": "Either", "^": "Different"}


def collect(a):
    groups, sites, other = {}, [], []
    positions = set()
    for n in a.nodes:
        op = OPS.get((n["kind"], n["integer"]))
        if op is None:
            continue
        idx = row(a.tokens, n["token"])["source"]
        if idx not in a.scope:
            continue
        pos = a.position(n, idx)
        require(a.sources[idx].tokens[pos][1] == op, "wrong bitwise operator")
        left = row(a.nodes, n["left"])
        right = left if op == "~" else row(a.nodes, n["right"])
        ty = left["type_id"]
        if ty == -1:
            require(n["type_id"] == -1 and not n["flags"] & 256, "unresolved bitwise operand")
            other.append((n["id"], "unchecked"))
            continue
        if ty not in range(2, 10) or ty != right["type_id"]:
            other.append((n["id"], "mixed"))
            continue
        require(n["type_id"] == (ty if n["kind"] == 19 or op == "~" else 0)
                and n["coerced_type"] == left["coerced_type"] == right["coerced_type"] == -1
                and (op != "~" or n["right"] == -1), "wrong bitwise operand types")
        conversion.numeric(a, ty)
        positions.add((idx, pos))
        key = op[0], ty
        sites.append((n["id"], n["left"], n["right"], groups.setdefault(key, len(groups))))
    require(groups, "no supported bitwise operators")
    a.counts.update(bitwise_sites=len(sites), bitwise_positions=len(positions),
                    bitwise_proofs=len(groups), bitwise_other=len(other))
    return dict(shapes=list(groups), sites=sites, other=other)


def shape(op, ty):
    width = TYPES[ty][3]
    return NAMES[op], width, max(32, width) - width


def proofs(shapes):
    lines = ["import Base", "import ./Bitwise.bend as B", ""]
    for i, key in enumerate(shapes):
        op, width, extra = shape(*key)
        args = f"B.{op}{{}},{width}n,{extra}n"
        lines.extend([f"def bits{i}() -> B.Agreement({args}):", f"  B.certify({args})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(line for line in proof.read_text().splitlines() if line.startswith("bits"))
    for i, key in enumerate(shapes):
        op, width, extra = shape(*key)
        args = f"+(.Bitwise_3a_{op}, ()) +{nat(width)} +{nat(extra)}"
        require(f"bits{i} : (Bitwise_3a_Agreement {args}) =" in lines, "wrong bitwise operation or widths")
