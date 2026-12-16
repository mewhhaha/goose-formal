"""Rounding obligations for conversions to binary32 and binary64."""
from . import bindings, conversion, resize
from .capture import chain, row
from .frontend import require
from .kernel import nat
from .layout import layout

FORMAT = "gooxedo-rounding-1"
WASM = True
LIBRARIES = ("Signed.bend", "Bits.bend", "Rounding.bend")
OPS = {(5, 10): 0xb4, (9, 10): 0xb5, (11, 10): 0xb6,
       (5, 11): 0xb9, (9, 11): 0xba, (10, 11): 0xbb}
SLOTS = {5: 0x7e, 9: 0x7e, 10: 0x7d, 11: 0x7c}


def machine(binary, index, src, dst):
    body, signature, info = binary.body(index)
    result = SLOTS[dst]
    require(signature == (bytes([SLOTS[src]]), bytes([result])), "wrong conversion signature")
    # Locals, save global 1, convert parameter 0, restore global 1, return.
    expected = (bytes([2, 1, result, 1, 0x7f]) + bytes.fromhex("2301210202402000")
                + bytes([OPS[src, dst]]) + bytes.fromhex("21010c000b2002240120010b"))
    require(body.data == expected, "wrong floating conversion body")
    return info


def instructions(binary, index):
    # WebAssembly.validate checks the immediate ranges and stack types.
    # Decode boundaries, including floats, so data bytes cannot count as ops.
    r, _, _ = binary.body(index)
    result = []
    while r.i < len(r.data):
        pos = r.base + r.i
        op = r.byte()
        if op in OPS.values():
            result.append((pos, op))
        elif op in (0x00, 0x01, 0x05, 0x0b, 0x0f, 0x1a, 0x1b) or 0x45 <= op <= 0xc4:
            continue
        elif op in (2, 3, 4):
            resize.signed(r, 33)
        elif op in (0x0c, 0x0d, 0x10, 0x3f, 0x40) or 0x20 <= op <= 0x24:
            r.u32()
        elif op == 0x0e:
            for _ in range(r.u32()+1):
                r.u32()
        elif op == 0x11 or 0x28 <= op <= 0x3e:
            r.u32()
            r.u32()
        elif op in (0x41, 0x42):
            resize.signed(r, 32 if op == 0x41 else 64)
        elif op in (0x43, 0x44):
            r.take(4 if op == 0x43 else 8)
        elif op == 0xfc:
            sub = r.u32()
            require(sub <= 7 or sub in (10, 11), "unsupported conversion prefix")
            if sub in (10, 11):
                r.u32()
            if sub == 10:
                r.u32()
        else:
            raise ValueError(f"unsupported instruction {op:#x} in function {index}")
    return result


def align(expected, actual):
    """Require a unique ordered embedding. Report extra instructions separately."""
    def scan(wanted, stream):
        matched = []
        for op in wanted:
            for pos, byte in stream:
                if byte == op:
                    matched.append(pos)
                    break
            else:
                raise ValueError(f"missing conversion opcode {op:#x}")
        return matched

    first = scan(expected, iter(actual))
    last = scan(reversed(expected), reversed(actual))
    require(first == last[::-1], "ambiguous conversion order")
    return first


def sequences(a, binary, report, sites, patterns):
    binary.page_limits()
    _, owners = bindings.ownership(a)
    grouped = {}
    for i in sites:
        root = owners[i]
        idx, start, end = a.bodies[report["wasm"]["functions"][root]["root"]]
        pos = a.position(a.nodes[i], idx)
        require(start < pos < end, "conversion outside function")
        grouped.setdefault(root, []).append((pos, i))
    result = {}
    for root, group in grouped.items():
        index = report["wasm"]["functions"][root]["index"]
        actual = instructions(binary, index)
        ordered = [i for _, i in sorted(group)]
        expected = [OPS[patterns[sites[i]][:2]] for i in ordered]
        matched = align(expected, actual)
        extra = [(pos, op) for pos, op in actual if pos not in matched]
        result[root] = dict(index=index, matched=list(zip(ordered, matched, strict=True)), extra=extra)
    return result


def collect(a, wasm, report):
    # Reuse the token, destination, policy and primitive layout checks.
    casts = conversion.inventory(a)
    sites = {}
    patterns = {}
    for i, why in casts["excluded"]:
        if why != "float":
            continue
        n = row(a.nodes, i)
        src, dst = row(a.nodes, n["left"])["type_id"], n["type_id"]
        require((src, dst) in OPS, f"unsupported floating conversion at {i}")
        key = src, dst, bool(n["flags"] & 512)
        sites[i] = patterns.setdefault(key, len(patterns))
    implicit = {}
    for call, param, arg in a.float_arguments:
        src, dst = row(a.nodes, arg)["type_id"], row(a.nodes, param)["type_id"]
        require((src, dst) == (5, 11) and arg not in sites and arg not in implicit,
                "unexpected implicit conversion")
        conversion.numeric(a, src)
        conversion.numeric(a, dst)
        implicit[arg] = patterns.setdefault((src, dst, False), len(patterns))
    require(patterns, "no supported floating conversions")
    binary = layout(wasm)
    groups = sequences(a, binary, report, sites | implicit, list(patterns))
    bodies = {}
    for root, (name, _, idx) in a.functions.items():
        fn = a.nodes[root]
        if not fn["flags"] & 4:
            continue
        _, start, end = a.bodies[root]
        words = [word for _, word in a.sources[idx].tokens[start:end+1]]
        if len(words) not in (7, 8) or words[:2] != ["{", "return"] or words[3] != "as":
            continue
        ret, = chain(a.nodes, a.nodes[fn["right"]]["first"])
        expr, = chain(a.nodes, ret["first"])
        if expr["id"] not in sites:
            continue
        arg, = chain(a.nodes, fn["first"])
        value = row(a.nodes, expr["left"])
        require(ret["kind"] == 33 and ret["symbol"] == fn["symbol"] and expr["kind"] == 45
                and value["kind"] == 17 and arg["symbol"] == value["symbol"] and
                a.position(value, idx) == start+2 and a.position(expr, idx) == start+3,
                "wrong conversion return or operand")
        index = report["wasm"]["functions"][root]["index"]
        info = machine(binary, index, value["type_id"], expr["type_id"])
        bodies[root] = dict(info=info, name=name, pattern=sites[expr["id"]])
    a.counts.update(rounding_sites=len(sites), rounding_arguments=len(implicit),
                    rounding_patterns=len(patterns), rounding_bodies=len(bodies),
                    rounding_sequences=len(groups), rounding_extra=sum(len(g["extra"]) for g in groups.values()))
    return dict(sites=sites, arguments=a.float_arguments, implicit=implicit, patterns=list(patterns),
                bodies=bodies, sequences=groups,
                wasm_sha256=report["wasm_sha256"],
                shapes=sorted({"exact" if src == 10 else "round" for src, _, _ in patterns}))


def proofs(shapes):
    lines = ["import Base", "import ./Rounding.bend as R", ""]
    if "exact" in shapes:
        lines.extend(["def promote(+s: Nat, +x: Nat) -> R.Exact(29n,s,x):",
                      "  R.exact(29n,s,x)", ""])
    if "round" in shapes:
        lines.extend(["def convert(+high: Bool, +tail: Nat, +room: Nat, +odd: Bool) ->",
                      "  R.Round(high,tail,room,odd):", "  R.round(high,tail,room,odd)", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(proof.read_text().splitlines())
    if "exact" in shapes:
        require(f"promote : ∀+x0 : Nat -> ∀+x1 : Nat -> (Rounding_3a_Exact +{nat(29)} +x0 +x1) =" in lines,
                "wrong promotion shift")
    if "round" in shapes:
        require(("convert : ∀+x0 : Bool -> ∀+x1 : Nat -> ∀+x2 : Nat -> ∀+x3 : Bool -> "
                 "(Rounding_3a_Round +x0 +x1 +x2 +x3) =") in lines, "wrong rounding statement")
