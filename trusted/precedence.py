"""Binary operator grouping and parse_precedence in the pinned compiler."""
from pathlib import Path

from . import lexer, resize, syntax
from .capture import row
from .frontend import require
from .kernel import nat, vector
from .layout import layout

FORMAT = "gooxedo-precedence-1"
WASM = True
LIBRARIES = ("Signed.bend", "Bits.bend", "Semantics.bend", "Binding.bend", "Precedence.bend")
LEVEL = syntax.PRECEDENCE | {".==": 3, ".!=": 3}


def source(a, root):
    idx, start, end = a.bodies[root]
    require(Path(a.paths[idx]).name == "parser.goose", "wrong precedence owner")
    words = [w for _, w in a.sources[idx].tokens]
    expected = b"{ if kind < T_DOTEQ || kind > T_OROR { return 0; } return PARSE_PRECEDENCE[kind - T_DOTEQ]; }"
    require(words[start:end+1] == [w for _, w in syntax.tokenize(expected) if w], "wrong precedence lookup")
    table = lexer.array(words, "PARSE_PRECEDENCE", "u8", 35)
    by_kind = {tag: LEVEL.get(op, 0) for op, tag in lexer.OPS.items()}
    require(table == [by_kind[i] for i in range(19, 54)], "precedence differs from grammar")
    model, = [a.sources[i] for i in a.scope if Path(a.paths[i]).name == "model.goose"]
    constants = [w for _, w in model.tokens]
    for name, value in (("T_DOTEQ", 19), ("T_OROR", 53)):
        at = lexer.literal(constants, name, [":", "i64", "="])
        require(constants[at:at+2] == [str(value), ";"], "wrong token range")
    return table


def machine(binary, index):
    m = resize.Machine(binary, index, b"\x7e", b"\x7e")
    m.match("""Global:1 Set:3 Block:64 Block:64 Block:64 Get:0 I64:19 LtS64 BrIf:0
               Get:0 I64:53 LeS64 BrIf:1 End I64:0 Set:1 Br:1 End""")
    base = m.next("I32")
    m.match("""I32:35 Resolve Set:4 Get:0 I64:19 Sub64 Tee:2 I64:35 Ge64 If:64
               I32:* Call:* Unreachable End Get:4 Get:2 Wrap64 Add32 I32:1 Resolve
               Load8:0 Extend32 Set:1 Br:0 End Get:3 WriteGlobal:1 Get:1 End""")
    require(m.i == len(m.code), "trailing precedence instructions")
    start, = [i for i, labels in binary.exports.items() if "_start" in labels]
    body, signature, _ = binary.body(start)
    require(signature == (b"", b""), "wrong start signature")
    ops = list(resize.decode(body))
    copies = [(i, ops[i-2][1]) for i, op in enumerate(ops) if op == ("Copy", None) and i >= 3
              and ops[i-3] == ("I32", base) and ops[i-2][0] == "I32" and ops[i-1] == ("I32", 35)]
    require(len(copies) == 1, "wrong precedence table initializer")
    position, address = copies[0]
    limit = binary.page_limits()["initial"] * 65536
    require(0 <= base <= limit - 35 and 0 <= address <= limit - 35, "precedence table outside memory")
    m.info.update(initializer=start, instruction=position, table=base, image=address)
    return m.info, binary.image(address, 35)["bytes"]


def operators(a):
    # A nested pair in different enclosing delimiters can override
    # precedence. Track delimiter identity, not just nesting depth.
    enclosing = {}
    for idx in a.scope:
        stack = []
        for pos, (_, word) in enumerate(a.sources[idx].tokens):
            if word in ("(", "[", "{"):
                stack.append(pos)
            elif word in (")", "]", "}"):
                stack.pop()
            elif word in LEVEL:
                enclosing[idx, pos] = stack[-1] if stack else -1
    sites = {}
    for n in a.nodes:
        if n["kind"] != 19:
            continue
        tok = row(a.tokens, n["token"])
        idx, op = tok["source"], tok["text"]
        if idx in a.scope:
            pos = a.position(n, idx)
            require(op in LEVEL and n["integer"] == tok["kind"] == lexer.OPS[op], "wrong binary token")
            sites[n["id"]] = (idx, pos, LEVEL[op])
    edges, grouped, rules = [], [], {}
    for i, (src, pos, p) in sites.items():
        for side in ("left", "right"):
            child = row(a.nodes, a.nodes[i][side])
            if child["kind"] != 19:
                continue
            j = child["id"]
            require(j in sites, "operator child outside source")
            idx, at, q = sites[j]
            right = side == "right"
            require(idx == src and (at > pos if right else at < pos), "wrong operand order")
            if enclosing[idx, at] != enclosing[src, pos]:
                grouped.append((i, j))
                continue
            require(q > p if right else q >= p, "incorrect precedence or associativity")
            edges.append((i, j, rules.setdefault((right, p, q), len(rules) + 1)))
    a.counts.update(binary_nodes=len(sites), binary_positions=len(set(sites.values())),
                    precedence_edges=len(edges), grouped_edges=len(grouped))
    return list(rules), edges, grouped


def collect(a, wasm, report):
    root, = [r for r, f in a.functions.items() if f[0] == "parse_precedence"]
    src = source(a, root)
    info, dst = machine(layout(wasm), report["wasm"]["functions"][root]["index"])
    require(src == dst, "wrong Wasm precedence table")
    rules, edges, grouped = operators(a)
    return dict(root=root, body=info, wasm_sha256=report["wasm_sha256"],
                shapes=[(src, dst), *rules], edges=edges, grouped=grouped)


def proofs(shapes):
    src, dst = ("[" + ",".join(f"{n}n" for n in table) + "]" for table in shapes[0])
    lines = ["import Base", "import ./Precedence.bend as P", "",
             f"def dispatch() -> P.Dispatch(19n,{src},{dst}):", f"  +k => P.dispatch(19n,{src},k)", ""]
    for i, (right, p, q) in enumerate(shapes[1:], 1):
        args = f"{right}{{}},{p}n,{q}n"
        lines.extend([f"def edge{i}() -> P.Edge({args}):", f"  P.edge({args},{{==}})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    entries = set(proof.read_text().splitlines())
    src, dst = (vector(map(nat, table)) for table in shapes[0])
    require(f"dispatch : (Precedence_3a_Dispatch +{nat(19)} +{src} +{dst}) =" in entries,
            "wrong kernel precedence tables")
    for i, (right, p, q) in enumerate(shapes[1:], 1):
        args = f"+(.{right}, ()) +{nat(p)} +{nat(q)}"
        require(f"edge{i} : (Precedence_3a_Edge {args}) =" in entries, "wrong kernel precedence pair")
