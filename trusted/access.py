"""Project typed parameter-rooted places, independently of whole-body coverage."""

from collections import Counter
import json

from .capture import TYPES, chain, row
from .frontend import require
from .kernel import contract_nat, digest

FORMAT = "gooxedo-reads-1"
LIBRARIES = ("Signed.bend", "Bits.bend", "Semantics.bend", "Access.bend")


def component(ty):
    """Wasm32 alignment of components stored inline in a root frame."""
    require(ty["storage"] == 0 and ty["tail"] == -1, "unsupported root storage")
    if 1 <= ty["id"] <= 11:
        return ty["size"]
    if ty["kind"] == 8:
        return 1
    if ty["kind"] == 7 or (ty["kind"] == 5 and ty["array_kind"] == 3):
        return 4
    raise ValueError("unsupported root component")


def records(a):
    layouts = {}
    for name, decl in a.records.items():
        owner = decl["id"]
        ty = row(a.types, decl["type_id"])
        root = bool(decl["flags"] & (1 << 43))
        offset, align = 0, 4 if root else 1
        fields = {}
        for j, field in enumerate(chain(a.nodes, decl["first"])):
            item = row(a.types, field["type_id"])
            label = row(a.tokens, field["token"])["text"]
            require(a.members[owner][label] == field and field["integer"] == (4*j if root else offset),
                    "wrong checked field location")
            size = item["size"]
            if root:
                alignment = component(item)
                offset = (offset + alignment - 1) // alignment * alignment
                align = max(align, alignment)
            fields[field["id"]] = dict(name=label, ordinal=j, type=item["id"],
                                        checked=field["integer"], offset=offset, size=size)
            offset += size
        size = (offset + align - 1) // align * align
        require(ty["declaration"] == owner and ty["first"] == decl["first"]
                and ty["size"] == (4*len(fields) if root else size), "wrong record identity or size")
        layouts[ty["id"]] = dict(name=name, declaration=owner, root=root, size=size, fields=fields)
    return layouts


def spine(a, n):
    """Only direct parameter chains. Reject cycles even in omitted expressions."""
    path = []
    seen = set()
    while n["kind"] in (21, 22) or n["kind"] == 18 and n["integer"] == 23:
        require(n["id"] not in seen, "cycle in read path")
        seen.add(n["id"])
        path.append(n)
        n = row(a.nodes, n["left"])
    if n["kind"] != 17 or n["symbol"] == -1:
        return None
    symbol = row(a.symbols, n["symbol"])
    if symbol["flags"] != 4 or symbol["owner"] not in a.functions:
        return None
    return symbol, [n, *reversed(path)]


def close_index(tokens, pos, end):
    depth = 1
    for i in range(pos+1, end):
        depth += (tokens[i][1] == "[") - (tokens[i][1] == "]")
        if not depth:
            return i
    raise ValueError("unclosed index in read path")


def project(a, layouts, sym, nodes):
    owner = sym["owner"]
    source, start, end = a.bodies[owner]
    param = row(a.nodes, sym["node"])
    tokens = a.sources[source].tokens
    last = a.position(nodes[0], source)
    require(start < last < end and sym["node"] in a.parameters[owner], "invalid read owner")
    ty = row(a.types, nodes[0]["type_id"])
    steps = []
    for j, n in enumerate(nodes[1:]):
        pos = a.position(n, source)
        out = row(a.types, n["type_id"])
        require(n["coerced_type"] == -1 and ty["storage"] == 0 and ty["length_storage"] == -1,
                "encoded or coerced read path")
        if n["kind"] == 18:
            require(ty["kind"] == 7 and ty["element"] == out["id"] and ty["flags"] in (0, 4)
                    and ty["size"] == 4 and pos == last, "wrong dereference in read path")
            steps.append(("Input" if not j else "Follow", ty["id"], out["id"], ty["flags"]))
        elif n["kind"] == 21:
            require(ty["kind"] == 8 and pos == last+2 and tokens[pos-1][1] == ".", "wrong member receiver")
            layout = layouts[ty["id"]]
            f = layout["fields"][n["symbol"]]
            require(f["type"] == out["id"] and f["name"] == tokens[pos][1] and f["size"] > 0
                    and f["offset"] + f["size"] <= layout["size"], "wrong field in read path")
            steps.append(("Member", ty["id"], out["id"], n["symbol"], f["offset"]))
            last = pos
        else:
            require(pos == last+1 and tokens[pos][1] == "[" and ty["element"] == out["id"]
                    and out["size"] > 0, "wrong array receiver or stride")
            last = close_index(tokens, pos, end)
            idx = row(a.nodes, n["right"])
            require(pos < a.position(idx, source) < last and row(a.types, idx["type_id"])["kind"] == 3,
                    "index expression outside brackets")
            if ty["kind"] == 6:
                require(ty["size"] == 8, "wrong slice width")
                kind = "Slice"
            elif ty["array_kind"] == 3:
                require(ty["kind"] == 5 and ty["size"] == 24, "wrong dynamic header")
                kind = "Growing"
            else:
                require(ty["kind"] == 5 and ty["array_kind"] == 0 and ty["count"] > 0
                        and ty["size"] == ty["count"] * out["size"], "wrong inline array size")
                kind = "Inline"
            steps.append((kind, ty["id"], out["id"], out["size"], ty["count"], idx["type_id"]))
        ty = out
    name, _, kind, bits, flags = TYPES[ty["id"]]
    require((ty["kind"], ty["count"], ty["flags"], ty["size"]) ==
            (kind, bits, flags, max(1, bits//8)), "wrong read scalar")
    steps.append(("Scalar", ty["id"], name, ty["size"]))
    key = (param["type_id"], nodes[0]["type_id"], tuple(steps))
    return key, (owner, param["id"], tuple(n["id"] for n in nodes))


def shape(steps):
    for step in steps:
        kind = step[0]
        if kind == "Input":
            continue
        if kind == "Member":
            yield (kind, step[4])
        elif kind == "Follow":
            yield (kind,)
        elif kind == "Scalar":
            yield (kind, step[3])
        else:
            yield (kind, step[3], step[4])


def collect(a):
    layouts = records(a)
    groups = {}
    counts = Counter()
    owners = set()
    for n in a.nodes:
        if n["kind"] not in (21, 22) or not 1 <= n["type_id"] <= 11:
            continue
        if row(a.tokens, n["token"])["source"] not in a.scope:
            continue
        found = spine(a, n)
        if found is None:
            counts["other_scalar_places"] += 1
            continue
        try:
            key, use = project(a, layouts, *found)
        except (ValueError, KeyError) as e:
            raise ValueError(f"read node {n['id']}: {e}") from e
        groups.setdefault(key, []).append(use)
        owners.add(use[0])
        counts["read_places"] += 1
    require(groups, "no parameter-rooted scalar places")
    shapes = {}
    paths = []
    for (param, actual, steps), uses in groups.items():
        operation = tuple(shape(steps))
        instance = shapes.setdefault(operation, len(shapes))
        paths.append(dict(parameter=param, receiver=actual, steps=steps, uses=uses, proof=instance))
    counts.update(read_functions=len(owners), read_paths=len(paths), read_proofs=len(shapes))
    a.counts.update(counts)
    return dict(records=layouts, paths=paths, shapes=list(shapes), counts=dict(counts))


def quote(place):
    result = ""
    for step in reversed(place):
        op = step[0]
        if op == "Scalar":
            result = f"A.Scalar{{{step[1]}n}}"
        elif op == "Member":
            result = f"A.Member{{{step[1]}n,{result}}}"
        elif op == "Follow":
            result = f"A.Follow{{{result}}}"
        else:
            count = f"{step[2]}n" if op == "Inline" else ""
            result = f"A.Element{{A.{op}{{{count}}},{step[1]}n,{result}}}"
    return result


def proofs(shapes):
    lines = ["import Base", "import ./Access.bend as A", ""]
    for i, shape in enumerate(shapes):
        lines.extend([f"def path{i}() -> A.Place:", "  " + quote(shape), "",
                      f"def read{i}() -> A.Correct(path{i}()):", f"  A.certify(path{i}())", ""])
    return "\n".join(lines)


def constructor(name, *args):
    fields = "()"
    for arg in reversed(args):
        fields = f"({arg}, {fields})"
    return f"(.Access_3a_{name}, {fields})"


def kernel_number(n):
    # Bend 2.0.41 splits larger natural literals into base-4096 digits.
    if n <= 4096:
        return contract_nat(n)
    return f"(Nat.add (Nat.mul {contract_nat(n//4096)} +{contract_nat(4096)}) {contract_nat(n%4096)})"


def kernel_term(place):
    result = ""
    for step in reversed(place):
        op = step[0]
        if op == "Scalar":
            result = constructor(op, kernel_number(step[1]))
        elif op == "Member":
            result = constructor(op, kernel_number(step[1]), result)
        elif op == "Follow":
            result = constructor(op, result)
        else:
            kind = constructor(op, kernel_number(step[2])) if op == "Inline" else constructor(op)
            result = constructor("Element", kind, kernel_number(step[1]), result)
    return "  " + result


def audit(shapes, proof):
    lines = proof.read_text().splitlines()
    positions = {line: i for i, line in enumerate(lines) if line.startswith(("path", "read"))}
    for i, place in enumerate(shapes):
        start = positions.get(f"path{i} : Access_3a_Place =")
        require(start is not None and start + 1 < len(lines) and lines[start+1] == kernel_term(place),
                f"wrong offset, stride or width in path{i}")
        require(f"read{i} : (Access_3a_Correct +path{i}) =" in positions, f"missing read{i} theorem")


def receipt(inputs, report, level, proof):
    return {"format": FORMAT, "optimization": level, "source": report["source"],
            "sources_sha256": report["sources_sha256"], "ir_sha256": report["ir_sha256"],
            "proof_sha256": digest(proof.read_bytes()), **inputs}


def compare(saved, current):
    # JSON serialization also normalizes the integer record and field keys.
    # Compare encodings to distinguish booleans from integers.
    require(saved.keys() == current.keys(), "wrong read receipt keys")
    for key, value in current.items():
        require(json.dumps(saved[key], sort_keys=True) == json.dumps(json.loads(json.dumps(value)), sort_keys=True),
                f"read receipt differs in {key}")
