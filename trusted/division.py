"""Model integer division and the optimizer's guarded floating division."""
from . import conversion, float_fold, resize
from .capture import chain, row
from .frontend import require
from .layout import layout

FORMAT = "gooxedo-division-3"
WASM = True
ORIGINAL = tuple(name + ".bend" for name in (
    "Signed", "Bits", "Semantics", "Goose", "Refine", "Bounds", "Residue", "Arithmetic", "Division"))
GUARDED = ORIGINAL + ("Rounding.bend", "FloatFold.bend")
LIBRARIES = GUARDED + ("Grid.bend", "GridBounds.bend", "FloatQuotient.bend")
FOLD = ("float", "fold")
GRID = ("float", "grid")
OPERATORS = {(19, 24): "/", (19, 25): "%", (36, 29): "/=", (36, 30): "%="}


def machine(binary, index, mod, unsigned):
    m = resize.Machine(binary, index, b"\x7e\x7e", b"\x7e")
    require(m.info["local_groups"] == [[3, "i64"], [1, "i32"]], "wrong division locals")
    m.match("""Global:1 Set:5 Block:64 Get:0 Set:3 Get:1 Set:4 Get:3 Get:4 Set:3 Set:4
               Get:3 Eqz64 If:64""")
    m.info["zero"] = m.abort(b"division by zero")
    m.match("Unreachable End")
    if not mod and not unsigned:
        m.match("Get:4 I64:-9223372036854775808 Eq64 Get:3 I64:-1 Eq64 And32 If:64")
        m.info["overflow"] = m.abort(b"signed integer overflow")
        m.match("Unreachable End")
    op = ("Rem" if mod else "Div") + ("U64" if unsigned else "S64")
    m.match(f"Get:4 Get:3 {op}")
    if mod and not unsigned:
        m.match("""Tee:4 I64:0 LtS64 If:64 Get:4 Get:3 I64:0 LtS64 If:126
                   I64:0 Get:3 Sub64 Else Get:3 End Add64 Set:4 End Get:4""")
    m.match("Set:2 Br:0 End Get:5 WriteGlobal:1 Get:2 End")
    require(m.i == len(m.code), "trailing division instructions")
    return m.info


def collect(a, wasm, report, *, version=3):
    groups, sites, other = {}, {}, []
    positions = set()
    for n in a.nodes:
        op = OPERATORS.get((n["kind"], n["integer"]))
        if not op:
            continue
        idx = row(a.tokens, n["token"])["source"]
        if idx not in a.scope:
            continue
        pos = a.position(n, idx)
        require(a.sources[idx].tokens[pos][1] == op, "wrong division operator")
        left, right = (row(a.nodes, n[side]) for side in ("left", "right"))
        ty = left["type_id"]
        if ty not in (5, 9) or ty != right["type_id"]:
            other.append((n["id"], ty, right["type_id"]))
            continue
        conversion.numeric(a, ty)
        require(n["type_id"] == (ty if n["kind"] == 19 else 0) and
                n["coerced_type"] == left["coerced_type"] == right["coerced_type"] == -1,
                "wrong division types")
        positions.add((idx, pos))
        key = op[0] == "%", ty == 9
        sites[n["id"]] = (left["id"], right["id"], groups.setdefault(key, len(groups)))
    binary = layout(wasm)
    fold = float_fold.collect(a, binary, report) if version >= 2 else None
    require(groups or fold, "no supported division or remainder")
    if fold:
        other.remove((fold["site"], 11, 11))
        groups[FOLD] = len(groups)
        if version >= 3:
            groups[GRID] = len(groups)
    bodies = {}
    for root, (name, _, idx) in a.functions.items():
        fn = a.nodes[root]
        if not fn["flags"] & 4:
            continue
        _, start, end = a.bodies[root]
        terms = [t for _, t in a.sources[idx].tokens[start:end+1]]
        if len(terms) != 7 or terms[:2] != ["{", "return"] or terms[3] not in ("/", "%"):
            continue
        args = list(chain(a.nodes, fn["first"]))
        if len(args) != 2 or args[0]["type_id"] not in (5, 9) or args[1]["type_id"] != args[0]["type_id"]:
            continue
        ret, = chain(a.nodes, a.nodes[fn["right"]]["first"])
        expr, = chain(a.nodes, ret["first"])
        require(ret["kind"] == 33 and ret["symbol"] == fn["symbol"] and expr["id"] in sites and a.position(expr, idx) == start+3,
                "wrong division return")
        lhs, rhs, shape = sites[expr["id"]]
        for arg, node, pos in zip(args, (a.nodes[lhs], a.nodes[rhs]), (2, 4), strict=True):
            require(node["kind"] == 17 and arg["symbol"] == node["symbol"] and
                    a.position(node, idx) == start+pos, "wrong division operand")
        index = report["wasm"]["functions"][root]["index"]
        require(binary.exports[index] == [name], "wrong division export")
        bodies[root] = dict(info=machine(binary, index, terms[3] == "%", args[0]["type_id"] == 9),
                            name=name, proof=shape)
    a.counts.update(division_sites=len(sites), division_positions=len(positions),
                    division_bodies=len(bodies), division_other=len(other))
    result = dict(shapes=list(groups), sites=sites, other=other, bodies=bodies, wasm_sha256=report["wasm_sha256"])
    if version >= 2:
        a.counts["division_folds"] = int(bool(fold))
    if fold:
        result["fold"] = fold
    return result


def proofs(shapes):
    lines = ["import Base", "import ./Division.bend as D", ""]
    for i, (mod, unsigned) in enumerate(shapes):
        if (mod, unsigned) == GRID:
            lines.insert(2, "import ./FloatQuotient.bend as Q")
            lines.extend(["def grids() -> Q.Bridge():", "  Q.certify()", ""])
            continue
        if (mod, unsigned) == FOLD:
            lines.insert(2, "import ./FloatFold.bend as F")
            lines.extend(["def folded() -> F.Agreement():", "  F.certify()", ""])
            continue
        args = f"{mod}{{}},{unsigned}{{}}"
        lines.extend([f"def op{i}() -> D.Agreement({args}):", f"  D.certify({args})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(proof.read_text().splitlines())
    for i, (mod, unsigned) in enumerate(shapes):
        if (mod, unsigned) == GRID:
            require("grids : FloatQuotient_3a_Bridge =" in lines, "wrong grid theorem")
            for name in ("Grid_3a_unique", "Grid_3a_tiny", "GridBounds_3a_divide",
                         "FloatQuotient_3a_narrow", "FloatQuotient_3a_capped"):
                require(any(line.startswith(f"{name} : ") for line in lines), "missing grid lemma")
            continue
        if (mod, unsigned) == FOLD:
            require("folded : FloatFold_3a_Agreement =" in lines, "wrong floating division theorem")
            for name in ("gate", "double__round", "convert", "wide"):
                require(any(line.startswith(f"FloatFold_3a_{name} : ") for line in lines), "missing rounding law")
            continue
        args = f"+(.{mod}, ()) +(.{unsigned}, ())"
        require(f"op{i} : (Division_3a_Agreement {args}) =" in lines, "wrong signedness or operation")
    if any(tuple(pair) not in (FOLD, GRID) for pair in shapes):
        for name in ("bounded", "magnitude"):
            require(any(line.startswith(f"Division_3a_{name} : ") for line in lines), "missing division law")


class Legacy:
    """Keep replay of integer-only receipts independent of the new projection."""
    FORMAT = "gooxedo-division-1"
    WASM = True
    LIBRARIES = ORIGINAL
    proofs = staticmethod(proofs)
    audit = staticmethod(audit)

    @staticmethod
    def collect(a, wasm, report):
        return collect(a, wasm, report, version=1)


class Guarded(Legacy):
    """The first floating projection took the midpoint bounds as inputs."""
    FORMAT = "gooxedo-division-2"
    LIBRARIES = GUARDED

    @staticmethod
    def collect(a, wasm, report):
        return collect(a, wasm, report, version=2)
