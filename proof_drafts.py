"""Propose the compiled side of a function that changes a local record.

One lemma per statement: its code runs in an arbitrary earlier record and
ends in one of a few arms, each of which goes on with the code behind it.
That code stays a variable, so the proof grows with the number of
statements and not with the number of paths through all of them.
Bend checks every lemma. A wrong proposal proves nothing.
"""

import re

import proof_paths
from proof_terms import Term, Unsupported

END = ("W.End", [], "{")
STORES = ("W.StoreByte", "W.Store32", "W.Store64", "W.Copy")


def parse(text):
    """Read emitted Bend data as nested (head, arguments, bracket)."""
    tokens = re.findall(r"[\w.]+|[{}(),\[\]]", text)
    pos = 0

    def many(close):
        nonlocal pos
        out = []
        while tokens[pos] != close:
            out.append(term())
            if tokens[pos] == ",":
                pos += 1
        pos += 1
        return out

    def term():
        nonlocal pos
        head = tokens[pos]
        pos += 1
        if head == "[":
            return "", many("]"), "["
        if pos < len(tokens) and tokens[pos] in "{(":
            bracket = tokens[pos]
            pos += 1
            args = many("}" if bracket == "{" else ")")
            if re.fullmatch(r"callee\d+(_\w+)?|return\d+|code_\w+", head):
                head = "Target." + head
            return head, args, bracket
        return head, None, ""

    return term()


def show(t):
    head, args, bracket = t
    if args is None:
        return head
    return head + bracket + ", ".join(map(show, args)) + {"{": "}", "(": ")", "[": "]"}[bracket]


def instructions(code):
    out = []
    while code[0] != "W.End":
        if not code[0].startswith("W.") or not code[1]:
            raise Unsupported("split code in a drafted function")
        out.append((code[0], code[1][:-1]))
        code = code[1][-1]
    return out


def sequence(items, tail):
    for head, args in reversed(items):
        tail = head, [*args, tail], "{"
    return tail


def ends(item):
    head, args = item
    return head in ("W.Block", "W.IfVoid", "W.IfElse") or head == "W.Step" and args[0][0] in STORES


def name(x):
    return Term("$" + x)


def subterms(t):
    yield t
    if t.name != "#":
        for a in t.args:
            yield from subterms(a)


def replaced(t, old, new):
    if t == old:
        return new
    if t.name == "#" or not t.args:
        return t
    return Term(t.name, tuple(replaced(a, old, new) for a in t.args))


W, S, G = ".Wasm_3a_", ".Semantics_3a_", ".Goose_3a_"
COMPARED = ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32")


class Drafts:
    def __init__(self, book, capture, target, names, kinds):
        self.book, self.capture, self.kinds = book, capture, kinds
        self.names = names
        book.opaque |= {"D.slot", "D.atom"}
        self.args = ", ".join(names)
        self.binders = ", ".join(f"+{n}: {kinds[n]}" for n in names)
        body = re.search(r"^def code\(\).*\n((?:  .*\n)+)", target, re.MULTILINE)[1]
        self.code = instructions(parse(body))
        main = max(i for i, (h, _) in enumerate(self.code) if h == "W.Block")
        self.before, self.after = self.code[:main], self.code[main + 1 :]
        self.parts = [[]]
        for item in instructions(self.code[main][1][0]):
            self.parts[-1].append(item)
            if ends(item):
                self.parts.append([])
        self.budget = self.reduce("Wasm_3a_allowance", self.term(self.sequence(self.code)))
        self.inputs = self.reduce("Target_3a_inputs", *map(name, names[:-1]))
        self.modulo = Term(S + "Modulo", (name("m"),))

    def sequence(self, items):
        return sequence(items, END)

    def reduce(self, fn, *args):
        return self.book.quote(self.book.invoke(fn, tuple(self.book.unquote(a) for a in args)))

    def term(self, t):
        """Turn emitted text into a reducible term."""
        head, args, bracket = t
        if args is None:
            return Term("#", (int(head[:-1]),))
        if bracket == "[":
            out = Term(".Nil")
            for a in reversed(args):
                out = Term(".Con", (self.term(a), out))
            return out
        if bracket == "(":
            return self.reduce("Target_3a_" + head.removeprefix("Target."), *map(self.term, args))
        short, _, ctor = head.rpartition(".")
        space = {"W": W, "S": S, "G": G, "": "."}[short]
        return Term(space + ctor, tuple(map(self.term, args)))

    # The state between two statements.
    def leaves(self, flow):
        """Drop decided checks. Keep the open branches of one statement."""
        if flow.name == W + "Fork":
            test, yes, no = flow.args
            if test.name in (".True", ".False"):
                return self.leaves(yes if test.name == ".True" else no)
            return test, self.leaves(yes), self.leaves(no)
        if flow.name != W + "Run":
            raise Unsupported("a statement of a drafted function leaves its block: " + flow.pretty()[:3000])
        return flow

    def state(self, flow):
        locals_, stack, stores = flow.args
        if stack != Term(W + "EmptyStack") or stores.name != W + "Stores":
            raise Unsupported("open operands between statements of a drafted function")
        temporaries = []
        while locals_.name == W + "SetAt":
            key, value, locals_ = locals_.args
            temporaries.append((key.args[0], value))
        frame = stores.args[1]
        if frame.name != W + "Copying":
            raise Unsupported("a drafted function without its frame")
        fields = []
        cells = frame.args[2]
        while cells.name == W + "Entry":
            fields.append((cells.args[0].args[0], cells.args[1].args[0], cells.args[2]))
            cells = cells.args[3]
        return temporaries, stores.args[0], frame.args[:2], fields


# How one stored field is generalized. A 32-bit field stays a number
# until an arm stores the constant -1.
TYPES = {"held": "D.Held", "dword": "Nat", "word": "Nat", "flag": "Bool"}


def kind(slots):
    names = {s.name for s in slots}
    if names <= {W + "Full32"}:
        return "dword"
    if names <= {W + "Full32", W + "AllOnes32", "D.slot"}:
        return "held"
    if names <= {W + "Long"}:
        return "word"
    if names <= {W + "Flag"}:
        return "flag"
    raise Unsupported("unsupported stored field " + ", ".join(s.pretty()[:60] for s in slots))


def held(slot, kind):
    """The argument that stands for one stored field."""
    if kind == "held" and slot.name == W + "Full32":
        return Term(".D.Natural", slot.args)
    if kind == "held" and slot.name == W + "AllOnes32":
        return Term(".D.AllOnes")
    return slot.args[0]


def stored(x, kind):
    if kind == "held":
        return Term("D.slot", (x,))
    return Term(W + {"dword": "Full32", "word": "Long", "flag": "Flag"}[kind], (x,))


def atom(x, kind):
    if kind == "held":
        return Term("D.atom", (x,))
    return Term(S + ("Bit" if kind == "flag" else "Word"), (x,))


def chain(items, end):
    for make in reversed(items):
        end = make(end)
    return end


IMPORTS = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as Target
import ./Drafts.bend as D
"""


def proof(book, capture, target, names, kinds):
    """Names are the parameters of Target.execution, with the modulus last."""
    d = Drafts(book, capture, target, names, kinds)
    env = d.reduce("Capture_3a_inputs", *(name(n) for n in names if re.fullmatch(r"p\d+", n)))
    tree = d.reduce("Capture_3a_tree")
    while tree.name == G + "Block":
        (tree,) = tree.args
    # Each statement that stores something ends one piece of code.
    steps = []
    while tree.name == G + "Let":
        steps.append((tree.args[0], tree.args[1]))
        tree = tree.args[2]
    slot = steps[0][0]
    if any(s != slot for s, _ in steps) or len(d.parts) != len(steps) + 2:
        raise Unsupported("statements and code of a drafted function do not line up")
    d.parts[-2:] = [d.parts[-2] + d.parts[-1]]
    out = [IMPORTS]
    count = len(steps)
    tail = "tail", None, ""
    out.append(f"def outside() -> W.Code:\n  {show(sequence(d.after, END))}")
    out.append(f"def rest{count}() -> W.Code:\n  {show(sequence(d.parts[count], END))}")
    out.append(f"def tree{count}() -> G.Expr:\n  {tree.pretty()}")
    for k in range(count - 1, -1, -1):
        out.append(f"def part{k}(+tail: W.Code) -> W.Code:\n  {show(sequence(d.parts[k], tail))}")
        out.append(f"def rest{k}() -> W.Code:\n  part{k}(rest{k + 1}())")
        out.append(f"def value{k}() -> G.Expr:\n  {steps[k][1].pretty()}")
        out.append(f"def tree{k}() -> G.Expr:\n  G.Let{{{slot.pretty()}, value{k}(), tree{k + 1}()}}")
    body = "W.Block", [("body", None, ""), ("outside", [], "(")], "{"
    out.append(f"def start(+body: W.Code) -> W.Code:\n  {show(sequence(d.before, body))}")
    budget = d.budget.pretty()
    empty = Term(W + "EmptyStack")
    saved = Term(W + "Plain", (Term(W + "Saved"),))
    entry = Term(W + "Run", (d.inputs, empty, Term(W + "Stores", (d.reduce("Wasm_3a_prepare", d.inputs, saved), saved))))

    def run(items, flow):
        code = d.term(d.sequence(items))
        return d.reduce("Wasm_3a_draft__run", code, flow, name("m"), d.budget)

    def execute(expr, scope):
        return d.reduce("Goose_3a_execute", expr, scope, d.modulo)

    first = d.leaves(run(d.before, entry))
    if type(first) is tuple:
        raise Unsupported("open branches before the local record exists")
    opened = Term(W + "Run", (first.args[0], empty, first.args[2]))
    flows, scopes = [], []
    flow, scope = opened, env
    shapes = []
    for k in range(count):
        result = d.leaves(run(d.parts[k], flow))
        value = execute(steps[k][1], scope)
        flows.append(result)
        scopes.append(value)
        ways = [d.state(leaf) for leaf in ends_of(result)]
        temporaries, layout, frame, fields = ways[0]
        params = [
            (f"h{f[1]}", kind([way[3][i][2] for way in ways])) for i, f in enumerate(fields)
        ]
        locals_ = []
        for i, (key, v) in enumerate(temporaries):
            # A local that every arm leaves alike needs no parameter.
            constant = all(way[0][i : i + 1] == [(key, v)] for way in ways) and all(
                t.name[1:] in names for t in subterms(v) if t.name.startswith("$")
            )
            locals_.append((key, v if constant else name(f"t{key}")))
        shapes.append((locals_, layout, frame, fields, params))
        flow = Term(W + "Run", (
            chain([lambda e, i=i, v=v: Term(W + "SetAt", (Term("#", (i,)), v, e)) for i, v in locals_], Term(W + "BaseLocals")),
            empty,
            Term(W + "Stores", (layout, Term(W + "Copying", (*frame, chain(
                [lambda e, f=f, p=p: Term(W + "Entry", (Term("#", (f[0],)), Term("#", (f[1],)), stored(name(p[0]), p[1]), e)) for f, p in zip(fields, params)],
                Term(W + "Unknown")))))),
        ))
        row = chain([lambda e, f=f, p=p: Term(S + "Field", (Term("#", (f[1],)), atom(name(p[0]), p[1]), e)) for f, p in sorted(zip(fields, params), key=lambda x: x[0][1])], Term(S + "EmptyRecord"))
        row = Term(S + "Good", (row,))
        # Earlier records stay in the environment, but no name finds them.
        scope = Term(G + "Bind", (slot, row, chain([lambda e, i=i: Term(G + "Bind", (slot, name(f"u{i}"), e)) for i in reversed(range(k))], env)))
        extra = [(f"t{key}", "W.Slot") for key, v in locals_ if v == name(f"t{key}")]
        ps = [*((n, TYPES[t]) for n, t in params), *extra]
        P = ", ".join(f"+{n}: {t}" for n, t in ps)
        out.append(f"def row{k}({', '.join(f'+{n}: {TYPES[t]}' for n, t in params)}) -> S.Value:\n  {row.pretty()}")
        out.append(f"def at{k}({d.binders}, {P}) -> W.Flow:\n  {flow.pretty()}")
        quantified = " -> ".join(f"@+{n}:{t}" for n, t in ps)
        A = ", ".join(n for n, _ in ps)
        out.append(
            f"def Claim{k}(+tail: W.Code, -next: @+v:S.Value -> S.Value, {d.binders}) -> Type:\n  {quantified} -> "
            f"{{D.finish(outside(),W.draft_run(tail,at{k}({d.args}, {A}),m,{budget}),m,{budget}) == next(row{k}({', '.join(n for n, _ in params)})) : S.Value}}"
        )
        shapes[-1] += (ps, scope, flow)

    def reach(k, leaf):
        """Arguments of the next claim at the end of one arm."""
        temporaries, layout, frame, fields = d.state(leaf)
        locals_, layout0, frame0, fields0, params, ps, _, _ = shapes[k]
        if [a for a, _ in temporaries] != [a for a, _ in locals_] or (layout, frame) != (layout0, frame0):
            raise Unsupported("arms of a drafted statement end in different shapes")
        values = [held(f[2], t).pretty() for f, (_, t) in zip(fields, params)]
        values += [v.pretty() for (key, v), (_, w) in zip(temporaries, locals_) if w == name(f"t{key}")]
        return ", ".join(values)

    def picture(k, node, mapping):
        if type(node) is tuple:
            test, yes, no = node
            return f"S.choose(S.bit({mapping(test).pretty()}), {picture(k, yes, mapping)}, {picture(k, no, mapping)})"
        return f"D.finish(outside(),W.draft_run(tail,at{k}({d.args}, {reach(k, node)}),m,{budget}),m,{budget})"

    m = "S.Modulo{m}"
    for k in range(count):
        node, value = flows[k], scopes[k]
        previous = shapes[k - 1] if k else None
        ps = [(f"u{i}", "S.Value") for i in range(k - 1)] + (previous[5] if k else [])
        P = "".join(f", +{n}: {t}" for n, t in ps)
        A = "".join(f", {n}" for n, _ in ps)
        known = {**kinds, **dict(ps)}
        pivots = pivots_of(node, known)

        def abstracted(t):
            for var, old, _ in pivots:
                t = replaced(t, old, name(var))
            return t

        scope = shapes[k - 1][6].pretty() if k else env.pretty()
        opened_ = f"at{k - 1}({d.args}, {', '.join(n for n, _ in previous[5])})" if k else opened.pretty()
        goal = f"S.chain(G.execute(value{k}(), {scope}, {m}), next)"
        C = "".join(f"+{v}: {t}, " for v, _, t in pivots)
        # A flag that decides a branch is also fixed inside the arms.
        node_ = over(node, abstracted)
        out.append(
            f"def arms{k}({C}+tail: W.Code, -next: @+v:S.Value -> S.Value, {d.binders}{P}, next_: Claim{k}(tail, next, {d.args})) ->\n"
            f"  {{{picture(k, node_, lambda t: t)} == S.chain({abstracted(value).pretty()}, next) : S.Value}}:\n" + split(book, node_, pivots, "  ", lambda leaf: f"next_({reach(k, leaf)})")
        )
        run_ = f"D.finish(outside(),W.draft_run(part{k}(tail),{opened_},m,{budget}),m,{budget})"
        call = "".join(f"{old.pretty()}, " for _, old, _ in pivots)
        rest = f"arms{k}({call}tail, next, {d.args}{A}, next_)"
        # A store has no branch, and the branches in front of it are
        # already spread over the code behind them. Only a block or an if
        # at the very end hands its open flow to that code.
        *front, last = d.parts[k]
        if last[0] != "W.Step":
            reached = d.leaves(run(front, shapes[k - 1][7] if k else opened))
            if type(reached) is tuple:
                raise Unsupported("open branches in front of a branch")
            flow_ = f"W.draft_run({show(sequence([last], END))},{reached.pretty()},m,{budget})"
            rest = (
                f"Equal.trans(S.Value,{run_},D.total(tail,outside(),{flow_},m,{budget}),{goal},\n"
                f"    D.spread(tail,outside(),{flow_},m,{budget}),\n    {rest})"
            )
        out.append(
            f"def step{k}(+tail: W.Code, -next: @+v:S.Value -> S.Value, {d.binders}{P}, next_: Claim{k}(tail, next, {d.args})) ->\n"
            f"  {{{run_} == {goal} : S.Value}}:\n  {rest}"
        )
    # The record is delivered as it stands. Every held field reads back.
    params, flow = shapes[-1][4], shapes[-1][7]
    final = book.quote(book.invoke("Wasm_3a_observe__draft", (book.unquote(finish(d, run, flow, count)),)))
    seen = [p for p, t in params if t == "held"]
    text = final.pretty()
    goal = f"row{count - 1}({', '.join(n for n, _ in params)})"
    lines = []
    for h in seen:
        read = f"W.scalar(D.slot({h}))"
        if text.count(read) != 1:
            raise Unsupported("a held field is not read once: " + text[:300])
        lines.append(f"  %Equal.sym(S.Value,{read},D.value({h}),D.held({h})) : {{{text.replace(read, '_')} == {goal} : S.Value}}")
        text = text.replace(read, f"D.value({h})")
    P = ", ".join(f"+{n}: {TYPES[t]}" for n, t in params)
    out.append(f"def delivered({P}) ->\n  {{{final.pretty()} == {goal} : S.Value}}:\n" + "\n".join([*lines, "  {==}"]))
    for k in range(count, 0, -1):
        qs = [(f"u{i}", "S.Value") for i in range(k - 1)] + shapes[k - 1][5]
        P = "".join(f", +{n}: {t}" for n, t in qs)
        scope = shapes[k - 1][6].pretty()
        A = ", ".join(n for n, _ in shapes[k - 1][5])
        head = (
            f"def from{k}({d.binders}{P}) ->\n  {{D.finish(outside(),W.draft_run(rest{k}(),at{k - 1}({d.args}, {A}),m,{budget}),m,{budget}) == "
            f"G.execute(tree{k}(), {scope}, {m}) : S.Value}}:\n  "
        )
        if k == count:
            out.append(head + f"delivered({', '.join(n for n, _ in params)})")
            continue
        out.append(head + follow(d, shapes, k, count, scope, m, "".join(f", {n}" for n, _ in qs)))
    out.append(
        f"def Target.execution({', '.join(names)}):\n" + "".join(f"  +{n} = {n}\n" for n in names) + "  " + follow(d, shapes, 0, count, env.pretty(), m, "")
    )
    return "\n\n".join(out) + "\n"


def ends_of(node):
    return [*ends_of(node[1]), *ends_of(node[2])] if type(node) is tuple else [node]


def over(node, change):
    """Change the open tests, but not the states behind them."""
    return (change(node[0]), over(node[1], change), over(node[2], change)) if type(node) is tuple else node


def pivots_of(node, known):
    """Name every comparison and flag that decides a branch."""
    found = []
    if type(node) is not tuple:
        return found
    tests = [node]
    while tests:
        test, *arms = tests.pop(0)
        tests += [n for n in arms if type(n) is tuple]
        seen = [test]
        while seen:
            x = seen.pop()
            flag = x.name.startswith("$") and known[x.name[1:]] == "Bool"
            if x.name in COMPARED or flag:
                if all(p[1] != x for p in found):
                    found.append((f"c{len(found)}", x, "Bool" if flag else "Cmp"))
            elif x.name != "#":
                seen += x.args
    return found


def split(book, node, pivots, indent, close):
    """Split the open comparisons until one arm remains."""
    while type(node) is tuple and node[0].name in (".True", ".False"):
        node = node[1] if node[0].name == ".True" else node[2]
    if type(node) is not tuple:
        return indent + close(node)
    for pivot in pivots:
        var, _, kind = pivot
        if any(t == name(var) for t in subterms(node[0])):
            break
    else:
        raise Unsupported("open test in a drafted function: " + node[0].pretty()[:200])
    lines = [f"{indent}match {var}:"]
    for ctor in ("LT", "EQ", "GT") if kind == "Cmp" else ("True", "False"):
        decided = lambda t: book.quote(book.unquote(replaced(t, name(var), Term("." + ctor))))
        lines += [f"{indent}  case {ctor}{{}}:", split(book, over(node, decided), pivots, indent + "    ", close)]
    return "\n".join(lines)


def results(book, value):
    """Read the arms of a source value in the form of leaves()."""
    if value.name == "Semantics_3a_choose":
        test, yes, no = value.args
        if test.name != S + "Good" or test.args[0].name != S + "Bit":
            raise Unsupported("open test in a drafted statement: " + test.pretty()[:200])
        return test.args[0].args[0], results(book, yes), results(book, no)
    for i, a in enumerate(value.args):
        # A strict operation waits for a choice below it.
        if a.name == "Semantics_3a_choose" and not value.name.startswith("."):
            test, *arms = a.args
            arms = [Term(value.name, (*value.args[:i], x, *value.args[i + 1 :])) for x in arms]
            return results(book, Term(a.name, (test, *(book.quote(book.unquote(x)) for x in arms))))
    if value.name != S + "Good" or value.args[0].name not in (S + "Field", S + "EmptyRecord"):
        raise Unsupported("a drafted statement without a record: " + value.pretty()[:200])
    fields = []
    row = value.args[0]
    while row.name == S + "Field":
        fields.append((row.args[0].args[0], row.args[1]))
        row = row.args[2]
    if [i for i, _ in fields] != list(range(len(fields))):
        raise Unsupported("a record with missing fields")
    return Term("row", tuple(a for _, a in fields))


def totality(book, capture):
    """Prove the source side the same way, one statement at a time."""
    names = [f"p{i}" for i in range(len(capture.parameters))]
    kinds = {n: capture.param_type(i) for i, n in enumerate(names)}

    def reduce(fn, *args):
        return book.quote(book.invoke(fn, tuple(map(book.unquote, args))))

    env = reduce("Capture_3a_inputs", *map(name, names))
    tree = reduce("Capture_3a_tree")
    while tree.name == G + "Block":
        (tree,) = tree.args
    exact = Term(S + "Exact")
    steps = []
    while tree.name == G + "Let":
        steps.append((tree.args[0], tree.args[1]))
        tree = tree.args[2]
    binders = ", ".join(f"+{n}: {kinds[n]}" for n in names)
    args = ", ".join(names)
    out = [
        "import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\nimport ./Signed.bend as Z\n"
        "import ./Bits.bend as B\nimport ./Capture.bend as C\nimport ./Safety.bend as Safety\nimport ./LAWS.bend as L",
        "def Total(value: S.Value) -> Type:\n  (&answer:S.Atom -> {value == S.Good{answer} : S.Value})",
    ]
    rest = f"tree{len(steps)}()"
    out.append(f"def {rest} -> G.Expr:\n  {tree.pretty()}")
    for k in range(len(steps) - 1, -1, -1):
        out.append(f"def value{k}() -> G.Expr:\n  {steps[k][1].pretty()}")
        out.append(f"def tree{k}() -> G.Expr:\n  G.Let{{{steps[k][0].pretty()}, value{k}(), tree{k + 1}()}}")
    scope, before = env, []
    later = []
    for k, (slot, expr) in enumerate(steps):
        value = reduce("Goose_3a_execute", expr, scope, exact)
        node = results(book, value)
        rows = ends_of(node)
        fields = []
        for i, column in enumerate(zip(*(r.args for r in rows))):
            shape = {a.name for a in column}
            t = {S + "Word": "Nat", S + "Bit": "Bool"}.get(*shape) if len(shape) == 1 else None
            fields.append((f"h{i}", t or "S.Atom"))

        def cells(row):
            return ", ".join((a.args[0] if t != "S.Atom" else a).pretty() for a, (_, t) in zip(row.args, fields))

        parameters = ", ".join(f"+{n}: {t}" for n, t in fields)
        row = chain(
            [lambda e, i=i, n=n, t=t: Term(S + "Field", (Term("#", (i,)), name(n) if t == "S.Atom" else Term(S + ("Word" if t == "Nat" else "Bit"), (name(n),)), e)) for i, (n, t) in enumerate(fields)],
            Term(S + "EmptyRecord"),
        )
        row = Term(S + "Good", (row,))
        out.append(f"def row{k}({parameters}) -> S.Value:\n  {row.pretty()}")
        quantified = " -> ".join(f"@+{n}:{t}" for n, t in fields)
        current = ", ".join(n for n, _ in fields)
        out.append(f"def Claim{k}(-next: @+v:S.Value -> S.Value) -> Type:\n  {quantified} -> Total(next(row{k}({current})))")
        known = {**kinds, **dict(before)}
        pivots = pivots_of(node, known)

        def abstracted(t):
            for var, old, _ in pivots:
                t = replaced(t, old, name(var))
            return t

        params = "".join(f", +{n}: {known[n]}" for n in known)
        actual = "".join(f", {n}" for n in known)
        choice = "".join(f"+{v}: {t}, " for v, _, t in pivots)
        body = split(book, over(node, abstracted), pivots, "  ", lambda leaf: f"next_({cells(leaf)})")
        out.append(f"def arms{k}({choice}-next: @+v:S.Value -> S.Value{params}, next_: Claim{k}(next)) ->\n  Total(S.chain({abstracted(value).pretty()}, next)):\n{body}")
        calls = "".join(f"{old.pretty()}, " for _, old, _ in pivots)
        # Earlier records stay in the environment, but no name finds them.
        older = [f"u{i}" for i in range(k - 1)]
        head = "".join(f", +{u}: S.Value" for u in older) + "".join(f", +{n}: {t}" for n, t in before)
        later.append((k, scope, head, f"arms{k}({calls}v => G.execute(tree{k + 1}(), G.Bind{{{slot.pretty()}, v, {scope.pretty()}}}, S.Exact{{}}){actual}, ", older, before, fields))
        scope = Term(G + "Bind", (slot, row, chain([lambda e, i=i: Term(G + "Bind", (slot, name(f"u{i}"), e)) for i in reversed(range(k))], env)))
        before = fields
    value = reduce("Goose_3a_execute", tree, scope, exact)
    older = "".join(f", +u{i}: S.Value" for i in range(len(steps) - 1))
    head = older + "".join(f", +{n}: {t}" for n, t in before)
    out.append(f"def from{len(steps)}({binders}{head}) ->\n  Total(G.execute({rest}, {scope.pretty()}, S.Exact{{}})):\n  ({value.args[0].pretty()},{{==}})")
    for k, scope, head, call, older, before, fields in reversed(later):
        fresh = [f"x{i}" for i in range(len(fields))]
        passed = [*names, *older, *([f"row{k - 1}({', '.join(n for n, _ in before)})"] if k else []), *fresh]
        body = f"{call}{' => '.join([*fresh, f'from{k + 1}(' + ', '.join(passed) + ')'])})"
        out.append(f"def from{k}({binders}{head}) ->\n  Total(G.execute(tree{k}(), {scope.pretty()}, S.Exact{{}})):\n  {body}")
    out.append(f"def L.defined({args}):\n  from0({args})")
    out.append(f"def Safety.total({args}):\n  L.defined({args})")
    return "\n\n".join(out) + "\n"


def finish(d, run, flow, count):
    inside = d.reduce("Wasm_3a_leave", run(d.parts[count], flow))
    return run(d.after, inside)


def follow(d, shapes, k, count, scope, m, args):
    """Apply the lemma of statement k in front of all later ones."""
    ps = shapes[k][5]
    slot = shapes[k][6].args[0].pretty()
    names = [n for n, _ in ps]
    earlier = [f"u{i}" for i in range(k - 1)]
    if k:
        earlier.append(f"row{k - 1}({', '.join(n for n, _ in shapes[k - 1][4])})")
    fresh = [f"x{i}" for i in range(len(names))]
    inner = f"from{k + 1}({', '.join([d.args, *earlier, *fresh])})"
    return (
        f"step{k}(rest{k + 1}(), v => G.execute(tree{k + 1}(), G.Bind{{{slot}, v, {scope}}}, {m}), {d.args}{args},\n    "
        + " => ".join([*fresh, inner]) + ")"
    )


def propose(bend, run, source, modules, capture):
    """Return the source proof, or None if it has to be found elsewhere, and the Wasm proof."""
    book = proof_paths.inspect(bend, run, source, modules, None)
    kinds = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = [*kinds, *capture.record_pointers, *capture.table_pointers, "dest", "m"]
    kinds.update((n, "Nat") for n in names if n not in kinds)
    target = modules.get("Target.bend")

    def search():
        try:
            total = totality(book, capture)
        except Unsupported:
            total = None
        return total, target and proof(book, capture, target, names, kinds)

    return proof_paths.reduce(search)
