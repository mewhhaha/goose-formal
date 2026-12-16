"""Finite shift operators, independently of operand evaluation."""
from . import conversion
from .capture import TYPES, row
from .frontend import require
from .kernel import nat

FORMAT = "gooxedo-shifts-1"
LIBRARIES = conversion.LIBRARIES[:-1] + ("Residue.bend", "Arithmetic.bend", "Shift.bend")
OPS = {(19, 43): "<<", (19, 44): ">>", (36, 45): "<<=", (36, 46): ">>="}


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
        require(a.sources[idx].tokens[pos][1] == op, "wrong shift operator")
        left, right = (row(a.nodes, n[side]) for side in ("left", "right"))
        src, count = left["type_id"], right["type_id"]
        if n["type_id"] == -1:
            require(src == count == -1 and not n["flags"] & 256, "invalid unchecked shift")
            other.append(n["id"])
            continue
        require(src in range(2, 10) and count in range(2, 10) and
                n["type_id"] == (src if n["kind"] == 19 else 0) and
                n["coerced_type"] == left["coerced_type"] == right["coerced_type"] == -1,
                "wrong shift types")
        conversion.numeric(a, src)
        conversion.numeric(a, count)
        positions.add((idx, pos))
        key = src, count, op[0] == "<"
        sites.append((n["id"], left["id"], right["id"], groups.setdefault(key, len(groups))))
    require(groups, "no supported shifts")
    a.counts.update(shift_sites=len(sites), shift_positions=len(positions),
                    shift_proofs=len(groups), shift_other=len(other))
    return dict(shapes=list(groups), sites=sites, other=other)


def shape(src, count, left):
    _, _, _, width, unsigned = TYPES[src]
    bits = width.bit_length() - 1
    extra = TYPES[count][3] - bits
    require(1 << bits == width and extra >= 0, "unsupported shift width")
    return "Left" if left else "Logical" if unsigned else "Arithmetic", bits, extra


def proofs(shapes):
    lines = ["import Base", "import ./Shift.bend as S", ""]
    for i, key in enumerate(shapes):
        op, bits, extra = shape(*key)
        args = f"S.{op}{{}},{bits}n,{extra}n"
        lines.extend([f"def shift{i}() -> S.Agreement({args}):", f"  S.certify({args})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(line for line in proof.read_text().splitlines() if line.startswith("shift"))
    for i, key in enumerate(shapes):
        op, bits, extra = shape(*key)
        args = f"+(.Shift_3a_{op}, ()) +{nat(bits)} +{nat(extra)}"
        require(f"shift{i} : (Shift_3a_Agreement {args}) =" in lines, "wrong shift operation or widths")
