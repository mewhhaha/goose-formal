"""Finite integer conversion obligations for checked casts and direct calls."""
from collections import Counter

from .capture import TYPES, row
from .frontend import require
from .kernel import nat

FORMAT = "gooxedo-casts-1"
LIBRARIES = tuple(name + ".bend" for name in (
    "Signed", "Bits", "Semantics", "Goose", "Refine", "Bounds", "Slices", "Leb", "Mask",
    "Groups", "Complement", "Conversion"))


def numeric(a, index):
    name, _, kind, bits, flags = TYPES[index]
    ty = row(a.types, index)
    require((ty["kind"], ty["count"], ty["flags"], ty["size"]) == (kind, bits, flags, bits // 8),
            f"incorrect primitive layout for {name}")
    return name


def inventory(a):
    # A token can have several checked copies, for example after specializing
    # a function. Account for untyped rows and floating conversions separately.
    source = {(i, pos) for i in a.scope for pos, (_, word) in enumerate(a.sources[i].tokens)
              if word == "as"}
    seen = set()
    typed = set()
    integers = set()
    groups = {}
    sites = []
    calls = []
    excluded = []
    counts = Counter(source=len(source))
    for n in a.nodes:
        if n["kind"] != 45:
            continue
        index = row(a.tokens, n["token"])["source"]
        if index not in a.scope:
            continue
        tokens = a.sources[index].tokens
        pos = a.position(n, index)
        wrap = tokens[pos+1][1] == "!"
        operand = row(a.nodes, n["left"])
        target = row(a.nodes, n["right"])
        src, dst = operand["type_id"], n["type_id"]
        require((index, pos) in source and wrap == bool(n["flags"] & 512)
                and target["kind"] == 38 and target["type_id"] == dst
                and a.position(target, index) == pos + 1 + wrap
                and n["coerced_type"] == operand["coerced_type"] == -1, "wrong cast type or policy")
        seen.add((index, pos))
        if dst == -1:
            require(src == -1 and not n["flags"] & 256, "unresolved checked cast")
            counts["untyped"] += 1
            excluded.append((n["id"], "untyped"))
            continue
        require(n["flags"] & 256 and src in range(2, 12) and dst in range(2, 12),
                "expected primitive numeric cast")
        require(numeric(a, dst) == tokens[pos+1+wrap][1], "wrong cast destination")
        numeric(a, src)
        typed.add((index, pos))
        if max(src, dst) >= 10:
            counts["float"] += 1
            excluded.append((n["id"], "float"))
            continue
        integers.add((index, pos))
        key = src, dst, wrap
        sites.append((n["id"], operand["id"], groups.setdefault(key, len(groups))))
        counts["wrapping" if wrap else "ordinary"] += 1
    require(seen == source, "missing source cast")
    counts.update(integer_positions=len(integers), untyped_positions=len(source - typed))
    for call, param, arg in a.integer_arguments:
        src = row(a.nodes, arg)["type_id"]
        dst = row(a.nodes, param)["type_id"]
        require(src in range(2, 10) and dst in range(2, 10), "unsupported integer argument")
        numeric(a, src)
        numeric(a, dst)
        counts["negative_literals" if (src, dst) == (5, 4) else "widened"] += 1
        calls.append((call, param, arg, groups.setdefault((src, dst, False), len(groups))))
    counts.update(explicit=len(sites), arguments=len(calls), proofs=len(groups))
    return dict(sites=sites, arguments=calls, excluded=excluded, counts=dict(counts), shapes=list(groups))


def collect(a):
    result = inventory(a)
    a.counts.update({"cast_" + k: v for k, v in result["counts"].items()})
    return result


def shape(src, dst, wrap):
    _, _, _, n, u = TYPES[src]
    _, _, _, m, v = TYPES[dst]
    return "Narrow" if n >= m else "Wide", min(n, m)-1, abs(n-m), [bool(u), bool(v), wrap]


def proofs(shapes):
    lines = ["import Base", "import ./Conversion.bend as C", ""]
    for i, key in enumerate(shapes):
        law, top, extra, flags = shape(*key)
        bs = ",".join(str(x) + "{}" for x in flags)
        args = f"{top}n,{extra}n,{bs}"
        lines.extend([f"def cast{i}() -> C.{law}({args}):", f"  C.prove_{law.lower()}({args})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(line for line in proof.read_text().splitlines() if line.startswith("cast"))
    for i, key in enumerate(shapes):
        law, top, extra, flags = shape(*key)
        bs = " ".join(f"+(.{x}, ())" for x in flags)
        expected = f"cast{i} : (Conversion_3a_{law} +{nat(top)} +{nat(extra)} {bs}) ="
        require(expected in lines, f"wrong kernel conversion {i}")
