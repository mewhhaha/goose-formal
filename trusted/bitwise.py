"""Finite conjunction, disjunction, XOR and complement on checked integer operands."""
from . import conversion
from .capture import TYPES, row
from .frontend import require
from .kernel import nat

FORMAT = "gooxedo-bitwise-2"
ORIGINAL = ("Signed.bend", "Bits.bend", "Semantics.bend", "Goose.bend", "Refine.bend",
             "Bounds.bend", "Slices.bend", "Mask.bend", "Bitwise.bend")
LIBRARIES = conversion.LIBRARIES + ("Bitwise.bend", "MixedBits.bend")
OPS = {(18, 48): "~", (19, 49): "&", (19, 50): "|", (19, 51): "^",
       (36, 31): "&=", (36, 32): "|=", (36, 33): "^="}
NAMES = {"~": "Invert", "&": "Both", "|": "Either", "^": "Different"}


def constant(a, n, idx, depth=0):
    """Match the small, checked i64 constant trees used as masks."""
    require(depth <= 8 and n["type_id"] == 5 and n["flags"] & 256
            and n["symbol"] == n["coerced_type"] == n["third"] == n["first"] == -1,
            "invalid bitwise constant expression")
    pos = a.position(n, idx)
    text = a.sources[idx].tokens[pos][1]
    if n["kind"] == 12:
        require(text.isascii() and text.isdecimal() and int(text) == n["integer"]
                and n["left"] == n["right"] == -1 and 0 <= n["integer"] < 1 << 63,
                "wrong bitwise integer literal")
        return n["integer"], pos, pos
    require(n["kind"] == 19 and n["aux"] == 5 and (n["integer"], text) in ((43, "<<"), (50, "|")),
            "expected a shift or OR in a bitwise constant")
    left = row(a.nodes, n["left"])
    right = row(a.nodes, n["right"])
    # Each mask is a shift of literals or a left-associated OR chain.
    # Mixed operators would need a separate precedence check.
    require(right["kind"] == 12 and (left["kind"] == 12 or
            (text == "|" and left["kind"] == 19 and left["integer"] == 50)),
            "unexpected grouping in bitwise constant")
    x, start, before = constant(a, left, idx, depth + 1)
    y, after, end = constant(a, right, idx, depth + 1)
    require(before + 1 == pos == after - 1 and (text == "|" or y < 64),
            "wrong bitwise constant operands or shift")
    result = x | y if text == "|" else x << y
    require(result < 1 << 63, "bitwise constant overflow")
    return result, start, end


def mixed(a, n, left, right, op, idx, pos):
    x, y = left["type_id"], right["type_id"]
    if op == "|=" and x >= 12 and y == 8:
        ref = row(a.types, x)
        if ref["kind"] != 7:
            return None
        symbol = row(a.symbols, left["symbol"])
        param = row(a.nodes, symbol["node"])
        require(ref["flags"] == 0 and ref["element"] == y and ref["size"] == 4
                and left["kind"] == 17 and x == symbol["type_id"] == param["type_id"]
                and param["kind"] == 4 and param["symbol"] == symbol["id"]
                and a.sources[idx].tokens[a.position(left, idx)][1] == row(a.tokens, symbol["name_token"])["text"],
                "expected an exclusive u32 lvalue")
        return 8, "reference", None
    if op == "|" and (x, y) == (4, 5):
        return 5, "signed-left", None
    if op == "|=" and (x, y) == (5, 6):
        return 5, "byte-right", None
    if op in ("&", "|", "|=") and x in (6, 8) and y == 5 and right["kind"] == 19:
        value, start, end = constant(a, right, idx)
        tokens = a.sources[idx].tokens
        require(start == pos + 2 and end + 1 < len(tokens)
                and tokens[pos + 1][1] == "(" and tokens[end + 1][1] == ")"
                and value < 1 << TYPES[x][3], "bitwise constant outside the destination or wrong span")
        return x, "constant", value
    return None


def collect(a, *, extended=True):
    groups, sites, other, constants = {}, [], [], []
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
        key = op[0], ty
        if ty not in range(2, 10) or ty != right["type_id"]:
            match = mixed(a, n, left, right, op, idx, pos) if extended else None
            if not match:
                other.append((n["id"], "mixed"))
                continue
            ty, mode, value = match
            key = op[0], ty, mode
            if value is not None:
                constants.append((n["id"], right["id"], value))
            if mode != "reference":
                conversion.numeric(a, left["type_id"])
            conversion.numeric(a, right["type_id"])
        require(n["type_id"] == (ty if n["kind"] == 19 or op == "~" else 0)
                and n["coerced_type"] == left["coerced_type"] == right["coerced_type"] == -1
                and (op != "~" or n["right"] == -1), "wrong bitwise operand types")
        if extended:
            require(n["symbol"] == n["third"] == n["first"] == -1 and n["flags"] & 256
                    and (n["kind"] != 19 or n["aux"] == ty), "wrong bitwise operation mode")
        conversion.numeric(a, ty)
        positions.add((idx, pos))
        sites.append((n["id"], n["left"], n["right"], groups.setdefault(key, len(groups))))
    require(groups, "no supported bitwise operators")
    a.counts.update(bitwise_sites=len(sites), bitwise_positions=len(positions),
                    bitwise_proofs=len(groups), bitwise_other=len(other))
    result = dict(shapes=list(groups), sites=sites, other=other)
    if extended:
        result["constants"] = constants
        a.counts["bitwise_constants"] = len(constants)
    return result


def shape(op, ty, mode=None):
    width = TYPES[ty][3]
    if mode == "signed-left":
        return "X.Wide", "X.wide", (31, 32, False, True)
    if mode == "byte-right":
        return "X.Wide", "X.wide", (7, 56, True, False)
    if mode == "constant":
        return "X.Small", "X.small", (NAMES[op], width, 64 - width, 32 - width)
    return "B.Agreement", "B.certify", (NAMES[op], width, max(32, width) - width)


def proofs(shapes):
    lines = ["import Base", "import ./Bitwise.bend as B"]
    if any(len(s) == 3 for s in shapes):
        lines.append("import ./MixedBits.bend as X")
    lines.append("")
    for i, key in enumerate(shapes):
        law, prove, params = shape(*key)
        args = ",".join(f"B.{v}{{}}" if isinstance(v, str) else
                        f"{v}{{}}" if type(v) is bool else f"{v}n" for v in params)
        lines.extend([f"def bits{i}() -> {law}({args}):", f"  {prove}({args})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(line for line in proof.read_text().splitlines() if line.startswith("bits"))
    for i, key in enumerate(shapes):
        law, _, params = shape(*key)
        tag = law.replace("B.", "Bitwise_3a_").replace("X.", "MixedBits_3a_")
        args = " ".join(f"+(.Bitwise_3a_{v}, ())" if isinstance(v, str) else
                        f"+(.{v}, ())" if type(v) is bool else "+"+nat(v) for v in params)
        require(f"bits{i} : ({tag} {args}) =" in lines, "wrong bitwise operation or widths")


class Legacy:
    """Replay the original equal-width projection without adding new claims."""
    FORMAT = "gooxedo-bitwise-1"
    OPS = OPS
    LIBRARIES = ORIGINAL
    proofs = staticmethod(proofs)
    audit = staticmethod(audit)

    @staticmethod
    def collect(a):
        return collect(a, extended=False)
