"""Non-null paths to narrowed immutable locals and parameters."""
from . import bindings
from .capture import chain, row
from .frontend import require
from .kernel import nat

FORMAT = "gooxedo-presence-1"
LIBRARIES = ("Presence.bend",)


def collect(a):
    lexical = bindings.inventory(a)
    targets = {}
    symbols = {}
    for i, owner, decl, _ in lexical["uses"]:
        n, d = row(a.nodes, i), row(a.nodes, decl)
        if n["type_id"] == d["type_id"]:
            continue
        sym = row(a.symbols, n["symbol"])
        require(sym["owner"] == owner and (d["kind"], sym["flags"]) in ((4, 4), (10, 0)),
                "expected immutable optional local or parameter")
        require(owner in a.bodies, "unsupported specialized narrowing")
        targets.setdefault(owner, {})[i] = sym["id"]
        symbols[sym["id"]] = decl
    require(symbols, "no optional reference narrowings")
    proofs = {}
    uses = {}
    for owner, wanted in targets.items():
        check_function(a, owner, wanted, symbols, uses, proofs)
    require(len(uses) == lexical["counts"]["narrowed"], "unvisited narrowed reference")
    a.counts.update(present_bindings=len(symbols), present_uses=len(uses))
    return dict(uses=uses, declarations=symbols, shapes=list(proofs))


def check_function(a, owner, wanted, symbols, uses, proofs):
    nodes = a.nodes
    fn = row(nodes, owner)
    index, start, end = a.bodies[owner]
    words = a.sources[index].tokens
    seen = set()
    closing, _ = bindings.scopes(words[start:end+1])

    def token(n, word):
        pos = a.position(n, index)
        require(start < pos < end and words[pos][1] == word, f"expected {word} in guard")
        return pos

    def check_position(n, test, positive, edge):
        cmp_pos = a.position(row(nodes, test), index)
        use_pos = a.position(n, index)
        test_node = row(nodes, edge)
        branch = a.position(test_node, index)
        if test_node["kind"] == 19:
            require(cmp_pos < branch < use_pos, "wrong short-circuit order")
            return
        arm = row(nodes, test_node["right"])
        first = token(arm, "{")
        last = start + closing[first-start]
        require(branch < cmp_pos < first and words[first-1][1] != "else", "wrong guard arm")
        if positive:
            require(first < use_pos < last, "reference outside guarded arm")
        elif test_node["third"] == -1:
            jump = row(nodes, arm["first"])
            require(first+1 == token(jump, "return") and words[last+1][1] != "else"
                    and last < use_pos, "wrong early return")
        else:
            require(words[last+1][1] == "else" and last+1 < use_pos, "missing alternative arm")

    def facts(n, positive, edge, depth=0):
        # The true edge of a conjunction requires both tests. The
        # false edge of a disjunction does too, with opposite polarity.
        if n["kind"] != 19 or n["type_id"] != 1 or n["symbol"] != -1:
            return {}
        left, right = row(nodes, n["left"]), row(nodes, n["right"])
        if n["integer"] == (52 if positive else 53):
            token(n, "&&" if positive else "||")
            return (facts(left, positive, edge, depth+1) |
                    facts(right, positive, edge, depth+1))
        if (n["integer"] != (38 if positive else 37) or left["kind"] != 17
                or left["symbol"] not in symbols or right["kind"] != 16):
            return {}
        decl = row(nodes, symbols[left["symbol"]])
        pos = token(n, "!=" if positive else "==")
        require(left["type_id"] == decl["type_id"] and a.position(left, index) == pos-1
                and token(right, "null") == pos+1, "wrong optional guard operand")
        return {left["symbol"]: (n["id"], positive, depth, edge)}

    def visit(n, live):
        i, kind = n["id"], n["kind"]
        require(i not in seen, "shared optional evaluation node")
        seen.add(i)
        if i in wanted:
            symbol = wanted[i]
            require(symbol in live, f"missing non-null path at {i}")
            test, positive, depth, edge = live[symbol]
            check_position(n, test, positive, edge)
            uses[i] = (owner, symbol, test, edge, proofs.setdefault((positive, depth), len(proofs)))
        if kind == 11:
            active = live
            for stmt in chain(nodes, n["first"]):
                active = active | visit(stmt, active)
        elif kind == 27:
            token(n, "if")
            cond, arm = row(nodes, n["left"]), row(nodes, n["right"])
            require(arm["kind"] == 11, "missing guarded block")
            visit(cond, live)
            visit(arm, live | facts(cond, True, i))
            if n["third"] != -1:
                visit(row(nodes, n["third"]), live | facts(cond, False, i))
            elif arm["first"] != -1:
                jump = row(nodes, arm["first"])
                if jump["kind"] == 33 and jump["next"] == -1 and jump["symbol"] == fn["symbol"]:
                    token(jump, "return")
                    return facts(cond, False, i)
        elif kind == 19 and n["integer"] in (52, 53) and n["symbol"] == -1:
            positive = n["integer"] == 52
            token(n, "&&" if positive else "||")
            left = row(nodes, n["left"])
            visit(left, live)
            visit(row(nodes, n["right"]), live | facts(left, positive, i))
        else:
            # Traverse nested expressions and loops without leaking
            # branch or iteration facts to siblings or subsequent visits.
            for field in ("left", "right", "third", "first"):
                for child in chain(nodes, n[field]):
                    visit(child, live)
        return {}

    visit(row(nodes, fn["right"]), {})


def proofs(shapes):
    lines = ["import Base", "import ./Presence.bend as P", ""]
    for i, (positive, depth) in enumerate(shapes):
        args = f"{positive}{{}},{depth}n,p,xs"
        lines.extend([f"def path{i}(+p: Nat, +xs: List<&2,Bool>) -> P.Safe({args}):",
                      f"  P.prove({args})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = set(proof.read_text().splitlines())
    for i, (positive, depth) in enumerate(shapes):
        stmt = (f"path{i} : ∀+x0 : Nat -> ∀+x1 : (List -.Q2 -Bool) -> "
                f"(Presence_3a_Safe +(.{positive}, ()) +{nat(depth)} +x0 +x1) =")
        require(stmt in lines, f"wrong kernel presence statement {i}")
