"""Translate a checked layout witness into finite equations for LayoutDag.bend."""
from dataclasses import dataclass
from itertools import chain

from tools import layout_witness as L


@dataclass(frozen=True)
class Equation:
    bodies: tuple
    answers: tuple
    ranks: tuple


def equation(witness, root, frame):
    # Dense renumbering within the reachable subgraph preserves key equality.
    # A repeated reference is still a second query of that same key.
    keys = {}
    bodies = {}

    def combine(op, items, default=0):
        items = list(items)
        if not items:
            return default
        while len(items) > 1:
            items = [(op, a, b) for a, b in zip(items[::2], items[1::2])] + (items[-1:] if len(items) % 2 else [])
        return items[0]

    def ref(i):
        if i not in keys:
            keys[i] = len(keys)
            bodies[i] = body(i)
        return ("Query", keys[i])

    def body(i):
        t = witness[i].row
        a = witness[i].answer
        k = t.kind
        members = [f.child for f in t.fields if not f.padding]
        if not frame:
            if k == L.INT:
                return int(t.storage != 0)
            if k == L.REF:
                return int(t.length_storage == 0)
            if k == L.ARRAY:
                if t.fixed_array():
                    return 0
                return 1 if t.array_kind in (L.VAR, L.LIMITED) else 2
            if k == L.STRUCT or (k == L.ENUM and t.flags & L.VARIABLE):
                base = 1 if k == L.ENUM else 0
                x = combine("Largest", chain([base], map(ref, members)))
                return ("Promote", x, 2) if t.root else x
            return 0
        # The independent equations for the subsidiary predicates and
        # region width select the same path for a cold and a valid cache.
        if a.image:
            return 24
        if a.run:
            return 32
        if t.root:
            def component(j):
                x = witness[j].row
                return 10 if x.kind == L.INT and x.storage == 1 else ref(j)
            return combine("Sum", map(component, members))
        if a.relative_tail:
            return ("Sum", 8, ref(members[-1]))
        if k == L.STRUCT and members:
            # Put all positive terms first. Witness validation already
            # checked signed intermediates in source order.
            total = combine("Sum", chain([t.size], map(ref, members)))
            return ("Subtract", total, sum(witness[j].row.size for j in members))
        if k == L.TUPLE:
            def slot(j):
                x = witness[j].row
                return 8 if x.kind == L.REF or (x.kind == L.INT and x.storage != 0) else ref(j)
            return combine("Sum", map(slot, t.edges()))
        if k == L.ENUM and t.declaration >= 0:
            payload = combine("Largest", map(ref, t.edges()))
            prefix = t.length_storage + (8 if a.region else 0)
            return ("Sum", prefix, payload) if prefix >= 0 else ("Subtract", payload, -prefix)
        return t.size

    ref(root)
    return Equation(tuple(bodies[i] for i in keys),
                    tuple(witness[i].answer.frame if frame else witness[i].answer.size_class for i in keys),
                    tuple(witness[i].rank for i in keys))


def literal(n):
    if n < 0:
        raise ValueError("negative numeral in layout equation")
    if n <= 256:
        return f"{n}n"
    return ("1n+" if n % 2 else "") + f"Z.twice({literal(n // 2)})"


def emit(eq, number):
    if len(eq.bodies) == 1 and type(eq.bodies[0]) is int:
        if eq.bodies != eq.answers:
            raise ValueError("constant differs from layout answer")
        n = f"size{number}()"
        h = literal(eq.ranks[0])
        yield f"def {n} -> Nat:\n  {literal(eq.bodies[0])}"
        yield (f"def check{number}(+c: D.Cache, +good: {{D.sound(c,[{n}]) == True{{}} : Bool}}) ->\n"
               f"  D.Leaf({n},{h},c):\n  D.leaf({n},{h},c,good)")
        return

    def term(t):
        if type(t) is int:
            return f"D.Constant{{{literal(t)}}}"
        if len(t) == 2:
            return f"q{number}_{t[1]}()"
        op, x, y = t
        return f"D.Combine{{D.{op}{{}},{term(x)},{term(y)}}}"

    def array(a):
        return "[" + ",".join(map(literal, a)) + "]"

    for i in sorted(range(len(eq.bodies)), key=eq.ranks.__getitem__):
        t = eq.bodies[i]
        yield f"def q{number}_{i}() -> D.Term:\n  D.Query{{{i}n,{term(t)}}}"
    w = f"answers{number}()"
    r = f"ranks{number}()"
    t = f"q{number}_0()"
    level = literal(eq.ranks[0] + 1)
    yield f"def {w} -> List<&2,Nat>:\n  {array(eq.answers)}"
    yield f"def {r} -> List<&2,Nat>:\n  {array(eq.ranks)}"
    yield (f"def check{number}(+c: D.Cache, +good: {{D.sound(c,{w}) == True{{}} : Bool}}) ->\n"
           f"  D.Correct(D.run({t},c,{r},{level}),{literal(eq.answers[0])},{w}):\n"
           f"  D.correct({t},c,{w},{r},{level},{{==}},good)")


def source(equations):
    header = "import Base\nimport ./LayoutDag.bend as D\nimport ./Signed.bend as Z"
    return "\n\n".join(chain([header], *(emit(e, i) for i, e in enumerate(equations)))) + "\n"
