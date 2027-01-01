"""Propose the compiled side of a function that changes a local record.

One lemma per statement: its code runs in an arbitrary earlier record and
ends in one of a few arms, each of which goes on with the code behind it.
That code stays a variable, so the proof grows with the number of
statements and not with the number of paths through all of them.
Bend checks every lemma. A wrong proposal proves nothing.
"""

import re
from dataclasses import dataclass

import proof_paths
import proof_search
from proof_terms import Term, Unsupported

END = ("W.End", [], "{")
STORES = ("W.StoreByte", "W.Store32", "W.Store64", "W.StoreNext64", "W.StoreField", "W.Copy")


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
TYPES = {"held": "D.Held", "dword": "Nat", "word": "Nat", "byte": "Nat", "flag": "Bool"}


def kind(slots):
    names = {s.name for s in slots}
    if names <= {W + "Full32"}:
        return "dword"
    if names <= {W + "Full32", W + "AllOnes32", "D.slot"}:
        return "held"
    if names <= {W + "Long"}:
        return "word"
    if names <= {W + "Small"}:
        return "byte"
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
    return Term(W + {"dword": "Full32", "word": "Long", "byte": "Small", "flag": "Flag"}[kind], (x,))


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


@dataclass(frozen=True)
class Stage:
    """The live locals, current draft and earlier bindings after one statement."""
    locals: list
    layout: Term
    frame: tuple
    columns: list
    parameters: list
    scope: Term
    flow: Term
    rows: int
    fixed: list
    scalar: int | None

    def shadowed(self):
        return [(f"u{i}", "S.Value") for i in range(self.rows - 1)]


def local_segments(code, steps):
    """Match the copy, scalar bindings and subsequent record assignments.

    Look through inlined blocks within a stored expression. Only a
    conditional update as a whole ends at the outer block.
    """
    parts, start = [], 0
    record = steps[0][0]
    for slot, value in steps:
        if value.name == G + "Share":
            (value,) = value.args
        for i in range(start, len(code)):
            head, args = code[i]
            op = args[0][0] if head == "W.Step" else None
            if slot != record:
                end = op == "W.Set"
            elif value.name == G + "If":
                end = head in ("W.Block", "W.IfVoid", "W.IfElse")
            else:
                end = op in STORES
            if end:
                parts.append(code[start:i + 1])
                start = i + 1
                break
        else:
            raise Unsupported("a local binding does not end at a statement boundary")
    return [*parts, code[start:]]


def scalar_value(value, key):
    """The source value of a scalar saved beside the draft."""
    x = name(f"b{key}")
    if value == W + "Flag":
        return "Bool", Term(S + "Good", (Term(S + "Bit", (x,)),))
    if value == W + "Offset":
        low = Term("Bits_3a_low", (Term("#", (32,)), x))
        return "Nat", Term(S + "Good", (Term(S + "Word", (low,)),))
    raise Unsupported("unsupported local beside a draft")


def sign_mask(node):
    """Match the 32-bit sign mask whose bits are tested in a draft."""
    word, top = Term("#", (32,)), Term("#", (31,))
    found = {}
    for leaf in ends_of(node):
        for part in subterms(leaf):
            if part.name != "Bits_3a_low" or part.args[0] != word:
                continue
            shift = part.args[1]
            if shift.name != "Semantics_3a_signed__shift" or shift.args[1] != top:
                continue
            wide = shift.args[0]
            if wide.name == "Bits_3a_extend" and wide.args[:2] == (top, word):
                found[part] = wide.args[2]
    return next(iter(found.items())) if len(found) == 1 else None


def proof(book, capture, target, names, kinds):
    """Names are the parameters of Target.execution, with the modulus last."""
    d = Drafts(book, capture, target, names, kinds)
    env = d.reduce("Capture_3a_inputs", *(name(n) for n in names if re.fullmatch(r"p\d+", n)))
    tree = d.reduce("Capture_3a_tree")
    blocks = 0
    while tree.name == G + "Block":
        (tree,) = tree.args
        blocks += 1
    # Each statement that stores something ends one piece of code.
    steps = []
    while tree.name == G + "Let":
        steps.append((tree.args[0], tree.args[1]))
        tree = tree.args[2]
    slot = steps[0][0]
    if any(s != slot for s, _ in steps):
        d.parts = local_segments([item for part in d.parts for item in part], steps)
        book.opaque.add("Semantics_3a_signed__shift")
    else:
        if len(d.parts) != len(steps) + 2:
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
        out.append(f"def tree{k}() -> G.Expr:\n  G.Let{{{steps[k][0].pretty()}, value{k}(), tree{k + 1}()}}")
    body = "W.Block", [("body", None, ""), ("outside", [], "(")], "{"
    out.append(f"def start(+body: W.Code) -> W.Code:\n  {show(sequence(d.before, body))}")
    budget = d.budget.pretty()
    empty = Term(W + "EmptyStack")
    saved = Term(W + "Plain", (Term(W + "Saved"),))
    declared = d.reduce("Wasm_3a_declared", d.term(d.sequence(d.code)), d.inputs)
    entry = Term(W + "Run", (declared, empty, Term(W + "Stores", (d.reduce("Wasm_3a_prepare", d.inputs, saved), saved))))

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
    bindings, values, rows = {}, {}, 0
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
        # Each read-only scalar retains a typed local. Its value stays
        # fixed while the following assignments change the draft.
        new = None
        if steps[k][0] != slot:
            # local_segments ends a scalar definition at W.Set.
            store = d.term(d.parts[k][-1][1][0])
            (number,) = store.args
            (new,) = number.args
            current = steps[k][0]
            if new in bindings or current in values:
                raise Unsupported("a scalar binding is reused beside a draft")
            variants = {dict(way[0])[new].name for way in ways}
            if len(variants) != 1:
                raise Unsupported("different local types on the arms of a scalar binding")
            ctor = variants.pop()
            scalar_type, values[current] = scalar_value(ctor, new)
            bindings[new] = (ctor, scalar_type)
        locals_ = []
        for i, (key, v) in enumerate(temporaries):
            if key in bindings:
                locals_.append((key, Term(bindings[key][0], (name(f"b{key}"),))))
                continue
            # A local that every arm leaves alike needs no parameter.
            constant = all(way[0][i : i + 1] == [(key, v)] for way in ways) and all(
                t.name[1:] in names for t in subterms(v) if t.name.startswith("$")
            )
            locals_.append((key, v if constant else name(f"t{key}")))
        flow = Term(W + "Run", (
            chain([lambda e, i=i, v=v: Term(W + "SetAt", (Term("#", (i,)), v, e)) for i, v in locals_], Term(W + "BaseLocals")),
            empty,
            Term(W + "Stores", (layout, Term(W + "Copying", (*frame, chain(
                [lambda e, f=f, p=p: Term(W + "Entry", (Term("#", (f[0],)), Term("#", (f[1],)), stored(name(p[0]), p[1]), e)) for f, p in zip(fields, params)],
                Term(W + "Unknown")))))),
        ))
        row = chain([lambda e, f=f, p=p: Term(S + "Field", (Term("#", (f[1],)), atom(name(p[0]), p[1]), e)) for f, p in sorted(zip(fields, params), key=lambda x: x[0][1])], Term(S + "EmptyRecord"))
        row = Term(S + "Good", (row,))
        # Only shadowed records are arbitrary. All the intermediate
        # scalar values and the latest record are still observable.
        if new is None:
            rows += 1
        scope, index = env, 0
        for bound, _ in steps[:k + 1]:
            if bound == slot:
                argument = row if index == rows - 1 else name(f"u{index}")
                index += 1
            else:
                argument = values[bound]
            scope = Term(G + "Bind", (bound, argument, scope))
        extra = [(f"t{key}", "W.Slot") for key, v in locals_ if v == name(f"t{key}")]
        cells = [(n, TYPES[t]) for n, t in params]
        fixed = [(f"b{i}", t) for i, (_, t) in bindings.items() if i != new]
        if new is None:
            free = cells + extra
            answer = f"row{k}({', '.join(n for n, _ in params)})"
        else:
            fixed += cells
            free = [(f"b{new}", bindings[new][1]), *extra]
            answer = values[steps[k][0]].pretty()
        ps = fixed + free
        P = ", ".join(f"+{n}: {t}" for n, t in ps)
        out.append(f"def row{k}({', '.join(f'+{n}: {TYPES[t]}' for n, t in params)}) -> S.Value:\n  {row.pretty()}")
        out.append(f"def at{k}({d.binders}, {P}) -> W.Flow:\n  {flow.pretty()}")
        quantified = " -> ".join(f"@+{n}:{t}" for n, t in free)
        A = ", ".join(n for n, _ in ps)
        bound = "".join(f", +{n}: {t}" for n, t in fixed)
        out.append(
            f"def Claim{k}(+tail: W.Code, -next: @+v:S.Value -> S.Value, {d.binders}{bound}) -> Type:\n  {quantified} -> "
            f"{{D.finish(outside(),W.draft_run(tail,at{k}({d.args}, {A}),m,{budget}),m,{budget}) == next({answer}) : S.Value}}"
        )
        shapes.append(Stage(locals_, layout, frame, params, ps, scope, flow, rows, fixed, new))

    def reach(k, leaf, all_args=False):
        """Arguments of the next claim at the end of one arm."""
        temporaries, layout, frame, fields = d.state(leaf)
        stage = shapes[k]
        if [a for a, _ in temporaries] != [a for a, _ in stage.locals] or (layout, frame) != (stage.layout, stage.frame):
            raise Unsupported("arms of a drafted statement end in different shapes")
        values = [n for n, _ in stage.fixed] if all_args else []
        if stage.scalar is not None:
            values.append(dict(temporaries)[stage.scalar].args[0].pretty())
        else:
            values.extend(held(f[2], t).pretty() for f, (_, t) in zip(fields, stage.columns))
        values += [v.pretty() for (key, v), (_, w) in zip(temporaries, stage.locals) if w == name(f"t{key}")]
        return ", ".join(values)

    def picture(k, node, mapping):
        if type(node) is tuple:
            test, yes, no = node
            return f"S.choose(S.bit({mapping(test).pretty()}), {picture(k, yes, mapping)}, {picture(k, no, mapping)})"
        return f"D.finish(outside(),W.draft_run(tail,at{k}({d.args}, {reach(k, node, True)}),m,{budget}),m,{budget})"

    m = "S.Modulo{m}"
    for k in range(count):
        node, value = flows[k], scopes[k]
        previous = shapes[k - 1] if k else None
        ps = previous.shadowed() + previous.parameters if k else []
        P = "".join(f", +{n}: {t}" for n, t in ps)
        A = "".join(f", {n}" for n, _ in ps)
        carry = "".join(f", {n}" for n, _ in shapes[k].fixed)
        known = {**kinds, **dict(ps)}
        pivots = pivots_of(node, known, by_depth=bool(bindings))

        abstracted = abstraction(pivots)
        scope = previous.scope.pretty() if k else env.pretty()
        opened_ = f"at{k - 1}({d.args}, {', '.join(n for n, _ in previous.parameters)})" if k else opened.pretty()
        combine = "S.chain" if steps[k][0] == slot else "S.bind"
        goal = f"{combine}(G.execute(value{k}(), {scope}, {m}), next)"
        C = "".join(f"+{v}: {t}, " for v, _, t in pivots)
        # A flag that decides a branch is also fixed inside the arms.
        node_ = over(node, abstracted)
        out.append(
            f"def arms{k}({C}+tail: W.Code, -next: @+v:S.Value -> S.Value, {d.binders}{P}, next_: Claim{k}(tail, next, {d.args}{carry})) ->\n"
            f"  {{{picture(k, node_, lambda t: t)} == {combine}({abstracted(value).pretty()}, next) : S.Value}}:\n" + split(book, node_, pivots, "  ", lambda leaf: f"next_({reach(k, leaf)})")
        )
        run_ = f"D.finish(outside(),W.draft_run(part{k}(tail),{opened_},m,{budget}),m,{budget})"
        call = "".join(f"{old.pretty()}, " for _, old, _ in pivots)
        # Compare the Wasm shift with its expansion once. Otherwise each
        # bit test in this statement computes the whole signed shift.
        step, actual = "arms", ""
        if mask := sign_mask(node_):
            shift, operand = mask

            def using(x):
                changed = over(node_, lambda t: replaced(t, shift, name(x)))
                return picture(k, changed, lambda t: t)

            right = f"{combine}({abstracted(value).pretty()}, next)"
            flags = "".join(f"{n}, " for n, _, _ in pivots)
            out.append(
                f"def masked{k}({C}+tail: W.Code, -next: @+v:S.Value -> S.Value, {d.binders}{P}, "
                f"+mask: Nat, shifted: {{{shift.pretty()} == mask : Nat}}, next_: Claim{k}(tail, next, {d.args}{carry})) ->\n"
                f"  {{{using('mask')} == {right} : S.Value}}:\n"
                f"  %shifted : {{{using('_')} == {right} : S.Value}}\n"
                f"  arms{k}({flags}tail, next, {d.args}{A}, next_)"
            )
            step = "masked"
            actual = f"W.shift_signed32({operand.pretty()},B.low(32n,31n)), {{==}}, "
        rest = f"{step}{k}({call}tail, next, {d.args}{A}, {actual}next_)"
        # A store has no branch, and the branches in front of it are
        # already spread over the code behind them. Only a block or an if
        # at the very end hands its open flow to that code.
        *front, last = d.parts[k]
        if last[0] != "W.Step":
            reached = d.leaves(run(front, previous.flow if k else opened))
            if type(reached) is tuple:
                raise Unsupported("open branches in front of a branch")
            flow_ = f"W.draft_run({show(sequence([last], END))},{reached.pretty()},m,{budget})"
            rest = (
                f"Equal.trans(S.Value,{run_},D.total(tail,outside(),{flow_},m,{budget}),{goal},\n"
                f"    D.spread(tail,outside(),{flow_},m,{budget}),\n    {rest})"
            )
        out.append(
            f"def step{k}(+tail: W.Code, -next: @+v:S.Value -> S.Value, {d.binders}{P}, next_: Claim{k}(tail, next, {d.args}{carry})) ->\n"
            f"  {{{run_} == {goal} : S.Value}}:\n  {rest}"
        )
    # The record is delivered as it stands. Every held field reads back.
    params, flow = shapes[-1].columns, shapes[-1].flow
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
        previous = shapes[k - 1]
        qs = previous.shadowed() + previous.parameters
        P = "".join(f", +{n}: {t}" for n, t in qs)
        scope = previous.scope.pretty()
        A = ", ".join(n for n, _ in previous.parameters)
        head = (
            f"def from{k}({d.binders}{P}) ->\n  {{D.finish(outside(),W.draft_run(rest{k}(),at{k - 1}({d.args}, {A}),m,{budget}),m,{budget}) == "
            f"G.execute(tree{k}(), {scope}, {m}) : S.Value}}:\n  "
        )
        if k == count:
            out.append(head + f"delivered({', '.join(n for n, _ in params)})")
            continue
        out.append(head + follow(d, shapes, k, count, scope, m, "".join(f", {n}" for n, _ in qs)))
    # Join the pieces by name. Comparing both whole programs would follow
    # every path through them again.
    ls, start = f"Target.inputs({', '.join(names[:-1])})", "start(rest0())"
    begun = declared.pretty()
    ready = f"W.Run{{{begun}, W.EmptyStack{{}}, W.Stores{{W.prepare({ls}, W.Plain{{W.Saved{{}}}}), W.Plain{{W.Saved{{}}}}}}}}"
    entered = f"D.finish(outside(),W.draft_run(body,{opened.pretty()},m,{budget}),m,{budget})"
    out.append(
        f"def entry(+body: W.Code, {d.binders}) ->\n  {{W.observe_draft(W.draft_run(start(body),{ready},m,{budget})) == {entered} : S.Value}}:\n  {{==}}"
    )
    inputs = f"C.inputs({', '.join(n for n in names if re.fullmatch('p[0-9]+', n))})"
    run_ = entered.replace("draft_run(body,", "draft_run(part0(rest1()),")
    value = f"S.chain(G.execute(value0(), {env.pretty()}, {m}), v => G.execute(tree1(), G.Bind{{{slot.pretty()}, v, {env.pretty()}}}, {m}))"
    out.append(f"def steps({d.binders}) ->\n  {{{run_} == {value} : S.Value}}:\n  {follow(d, shapes, 0, count, env.pretty(), m, '')}")
    out.append(
        f"def source({d.binders}) ->\n  {{G.eval(C.tree(),{inputs},{m}) == {value} : S.Value}}:\n"
        f"  D.prepared(C.tree(),{inputs},m,{'G.Block{' * blocks}tree0(){'}' * blocks},{{==}})"
    )
    same = "{==}"
    if bindings:
        out.append(f"def same_code() -> {{ {start} == Target.code() : W.Code }}:\n  {{==}}")
        same = "same_code()"
    out.append(
        f"def Target.execution({', '.join(names)}):\n" + "".join(f"  +{n} = {n}\n" for n in names)
        + f"  D.joined(Target.code(),{start},{ls},m,\n    {run_},\n    {value},\n    G.eval(C.tree(),{inputs},{m}),{same},\n"
        f"    Equal.trans(S.Value,W.run_drafted({start},{ls},m),W.observe_draft(W.draft_run({start},{ready},m,{budget})),\n      {run_},\n"
        f"      D.opened({start},{ls},m,{budget},{begun},{{==}},{{==}}),entry(rest0(),{d.args})),\n"
        f"    steps({d.args}),source({d.args}))"
    )
    return "\n\n".join(out) + "\n"


def ends_of(node):
    return [*ends_of(node[1]), *ends_of(node[2])] if type(node) is tuple else [node]


def over(node, change):
    """Change the open tests and the states behind them."""
    return (change(node[0]), over(node[1], change), over(node[2], change)) if type(node) is tuple else change(node)


def pivots_of(node, known, *, by_depth=False):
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
            flag = x.name == "Semantics_3a_safe" or x.name.startswith("$") and known[x.name[1:]] == "Bool"
            if x.name in COMPARED or flag:
                previous = next((p for p in found if p[1] == x), None)
                if previous is None:
                    found.append((f"c{len(found)}", x, "Bool" if flag else "Cmp"))
                elif by_depth:
                    # A short arm can reach the same comparison before
                    # the long arm. Bend matches binders in order.
                    found.remove(previous)
                    found.append(previous)
            elif x.name != "#":
                seen += x.args
    return found


def abstraction(pivots):
    def change(t):
        for var, old, _ in pivots:
            t = replaced(t, old, name(var))
        return t

    return change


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
    """Read the arms of a source value in the form of leaves().

    A strict operation waits for the first choice or check below it.
    """
    if value.name in (S + "Good", S + "Fault"):
        return value
    for t in subterms(value):
        if t.name == "Semantics_3a_choose" and t.args[0].name == S + "Good" and t.args[0].args[0].name == S + "Bit":
            test = t.args[0].args[0].args[0]
        elif t.name == "Semantics_3a_checked":
            test = t.args[0]
        else:
            continue
        if test.name not in (".True", ".False"):
            return test, *(
                results(book, book.quote(book.unquote(replaced(value, test, Term(c))))) for c in (".True", ".False")
            )
    raise Unsupported("open source value: " + value.pretty()[:300])


def fields_of(value):
    row = value.args[0]
    fields = []
    while row.name == S + "Field":
        if row.args[0].args[0] != len(fields):
            raise Unsupported("a record with missing fields")
        fields.append(row.args[1])
        row = row.args[2]
    if row.name != S + "EmptyRecord":
        raise Unsupported("a drafted statement without a record: " + value.pretty()[:200])
    return fields


def totality(book, capture, requires):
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
    slot = steps[0][0]
    if any(s != slot for s, _ in steps):
        raise Unsupported("another binding beside a local record")
    binders = ", ".join(f"+{n}: {kinds[n]}" for n in names)
    args = ", ".join(names)
    out = [
        "import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\nimport ./Signed.bend as Z\n"
        "import ./Bits.bend as B\nimport ./Capture.bend as C\nimport ./Safety.bend as Safety\nimport ./LAWS.bend as L"
        + ("\nimport ./Requires.bend as Requires\nimport ./Assume.bend as U\nimport ./Query.bend as Q" if requires else ""),
        "def Total(value: S.Value) -> Type:\n  (&answer:S.Atom -> {value == S.Good{answer} : S.Value})",
    ]
    final = tree
    for k in range(len(steps), -1, -1):
        if k < len(steps):
            out.append(f"def value{k}() -> G.Expr:\n  {steps[k][1].pretty()}")
            tree = f"G.Let{{{slot.pretty()}, value{k}(), tree{k + 1}()}}"
        out.append(f"def tree{k}() -> G.Expr:\n  {tree if type(tree) is str else tree.pretty()}")
    last = f"tree{len(steps)}()"

    # Each part of the entry condition excludes the fault of one statement.
    conditions = []
    if requires:
        rest = reduce("Requires_3a_entry")
        while rest.name == G + "Binary" and rest.args[0] == Term(S + "And"):
            conditions.append(rest.args[1])
            rest = rest.args[2]
        conditions.append(rest)
    truths = [reduce("Goose_3a_execute", c, env, exact) for c in conditions]
    holds = lambda text: f"{{{text} == S.bit(True{{}}) : S.Value}}"
    truth = lambda j: f"G.execute(condition{j}(), {env.pretty()}, S.Exact{{}})"
    premise = [holds(truth(j)) for j in range(len(conditions))]
    entering = []
    for j, condition in enumerate(conditions):
        out.append(f"def condition{j}() -> G.Expr:\n  {condition.pretty()}")
    for j in range(len(conditions) - 1):
        node = results(book, truths[j])
        pivots = pivots_of(node, kinds)
        first = abstraction(pivots)(truths[j]).pretty()

        def close(leaf):
            if leaf.name == S + "Fault":
                return f"U.absurd({holds('S.Fault{}')} & {holds('b')}, S.Fault{{}}, ok, no => no)"
            return f"U.both_hold({leaf.args[0].args[0].pretty()}, b, ok)"

        choice = "".join(f"+{v}: {t}, " for v, _, t in pivots)
        body = split(book, over(node, abstraction(pivots)), pivots, "  ", close)
        out.append(f"def both{j}({choice}{binders}, +b: S.Value, ok: {holds(f'S.binary_with(S.And{{}}, S.Exact{{}}, {first}, b)')}) ->\n"
                   f"  {holds(first)} & {holds('b')}:\n{body}")
        rest = chain(
            [lambda e, i=i: f"S.binary_with(S.And{{}}, S.Exact{{}}, {truth(i)}, {e})" for i in range(j + 1, len(conditions) - 1)],
            truth(len(conditions) - 1),
        )
        calls = "".join(f"{old.pretty()}, " for _, old, _ in pivots)
        entering.append((rest, f"both{j}({calls}{args}, {rest}, "))

    scope, before = env, []
    later, spent = [], set()
    for k, (_, expr) in enumerate(steps):
        value = reduce("Goose_3a_execute", expr, scope, exact)
        node = results(book, value)
        rows = [fields_of(r) for r in ends_of(node) if r.name != S + "Fault"]
        fields, cells = [], []
        for i, column in enumerate(zip(*rows, strict=True)):
            shape = {a.name for a in column}
            t = {S + "Word": "Nat", S + "Bit": "Bool"}.get(*shape) if len(shape) == 1 else None
            # A field that no arm has changed yet is still the argument.
            if len(set(column)) == 1 and all(x.name[1:] in names for x in subterms(column[0]) if x.name.startswith("$")):
                cells.append(column[0])
                continue
            fields.append((i, f"h{i}", t or "S.Atom"))
            cells.append(Term(S + ("Word" if t == "Nat" else "Bit"), (name(f"h{i}"),)) if t else name(f"h{i}"))
        fresh = [(n, t) for _, n, t in fields]

        def reached(leaf):
            if leaf.name == S + "Fault":
                return "(S.Bit{True{}}, ok)"
            row = fields_of(leaf)
            return f"next_({', '.join((row[i].args[0] if t != 'S.Atom' else row[i]).pretty() for i, _, t in fields)})"

        row = Term(S + "Good", (chain([lambda e, i=i, a=a: Term(S + "Field", (Term("#", (i,)), a, e)) for i, a in enumerate(cells)], Term(S + "EmptyRecord")),))
        quantified = "".join(f"@+{n}:{t} -> " for n, t in fresh)
        out.append(f"def Claim{k}(-next: @+v:S.Value -> S.Value, {binders}) -> Type:\n  {quantified}(&answer:S.Atom -> {{next({row.pretty()}) == S.Good{{answer}} : S.Value}})")
        known = {**kinds, **dict(before)}
        pivots = pivots_of(node, known)
        abstracted = abstraction(pivots)
        # The check that can fail is the one that a condition rules out.
        checks = {old for _, old, _ in pivots if old.name == "Semantics_3a_safe"}
        used = [j for j, t in enumerate(truths) if j not in spent and checks & set(subterms(t))][:1]
        if any(r.name == S + "Fault" for r in ends_of(node)) and not used:
            raise Unsupported("a statement can fault and no condition excludes it: " + value.pretty()[:200])
        spent.update(used)
        ok = "".join(f", ok: {holds(abstracted(truths[j]).pretty())}" for j in used)
        params = "".join(f", +{n}: {known[n]}" for n in known)
        actual = "".join(f", {n}" for n in known)
        choice = "".join(f"+{v}: {t}, " for v, _, t in pivots)
        body = split(book, over(node, abstracted), pivots, "  ", reached)
        out.append(f"def arms{k}({choice}-next: @+v:S.Value -> S.Value{params}{ok}, next_: Claim{k}(next, {args})) ->\n  Total(S.chain({abstracted(value).pretty()}, next)):\n{body}")
        calls = "".join(f"{old.pretty()}, " for _, old, _ in pivots)
        # Earlier records stay in the environment, but no name finds them.
        older = [f"u{i}" for i in range(k - 1)]
        head = "".join(f", +{u}: S.Value" for u in older) + "".join(f", +{n}: {t}" for n, t in before)
        call = f"arms{k}({calls}v => G.execute(tree{k + 1}(), G.Bind{{{slot.pretty()}, v, {scope.pretty()}}}, S.Exact{{}}){actual}{''.join(f', ok{j}' for j in used)}, "
        later.append((k, scope, head, call, older, scope.args[1].pretty() if k else None, [n for n, _ in fresh], sorted(spent)))
        scope = Term(G + "Bind", (slot, row, chain([lambda e, i=i: Term(G + "Bind", (slot, name(f"u{i}"), e)) for i in reversed(range(k))], env)))
        before = fresh
    premises = lambda gone: "".join(f", ok{j}: {premise[j]}" for j in range(len(premise)) if j not in gone)
    value = reduce("Goose_3a_execute", final, scope, exact)
    head = "".join(f", +u{i}: S.Value" for i in range(len(steps) - 1)) + "".join(f", +{n}: {t}" for n, t in before)
    out.append(f"def from{len(steps)}({binders}{head}{premises(spent)}) ->\n  Total(G.execute({last}, {scope.pretty()}, S.Exact{{}})):\n  ({value.args[0].pretty()},{{==}})")
    for i, (k, scope, head, call, older, row, fresh, gone) in reversed(list(enumerate(later))):
        earlier = later[i - 1][-1] if i else []
        passed = [*names, *older, *([row] if k else []), *(f"x{n}" for n in fresh), *(f"ok{j}" for j in range(len(premise)) if j not in gone)]
        body = f"{call}{''.join(f'x{n} => ' for n in fresh)}from{k + 1}({', '.join(passed)}))"
        out.append(f"def from{k}({binders}{head}{premises(earlier)}) ->\n  Total(G.execute(tree{k}(), {scope.pretty()}, S.Exact{{}})):\n  {body}")
    if requires:
        # One part of the condition at a time, because a match needs a parameter.
        body = f"from0({', '.join([args, *(f'ok{j}' for j in range(len(entering))), 'rest'])})"
        for j, (rest, _) in reversed(list(enumerate(entering))):
            known = "".join(f", ok{i}: {premise[i]}" for i in range(j))
            out.append(f"def enter{j}({binders}{known}, pair: {premise[j]} & {holds(rest)}) ->\n  Total(G.execute(tree0(), {env.pretty()}, S.Exact{{}})):\n  (ok{j}, rest) = pair\n  {body}")
            body = f"enter{j}({', '.join([args, *(f'ok{i}' for i in range(j))])}, {entering[j][1]}rest))"
        repeat = "".join(f"  +{n} = {n}\n" for n in names)
        out.append(f"def L.defined({args}, allowed):\n{repeat}  {re.sub(r'[(, ]rest[)]', lambda m: m[0].replace('rest', 'allowed'), body)}")
        out.append(f"def Safety.total({args}, allowed):\n  L.defined({args}, allowed)")
        out.append(proof_search.witness(capture, names, requires))
    else:
        out.append(f"def L.defined({args}):\n  from0({args})")
        out.append(f"def Safety.total({args}):\n  L.defined({args})")
    return "\n\n".join(out) + "\n"


def finish(d, run, flow, count):
    inside = d.reduce("Wasm_3a_leave", run(d.parts[count], flow))
    return run(d.after, inside)


def follow(d, shapes, k, count, scope, m, args):
    """Apply the lemma of statement k in front of all later ones."""
    stage = shapes[k]
    slot = stage.scope.args[0].pretty()
    earlier = [n for n, _ in shapes[k - 1].shadowed()] if k else []
    if k and stage.scalar is None:
        earlier.append(f"row{k - 1}({', '.join(n for n, _ in shapes[k - 1].columns)})")
    fresh = [f"x{i}" for i in range(len(stage.parameters) - len(stage.fixed))]
    inner = f"from{k + 1}({', '.join([d.args, *earlier, *(n for n, _ in stage.fixed), *fresh])})"
    return (
        f"step{k}(rest{k + 1}(), v => G.execute(tree{k + 1}(), G.Bind{{{slot}, v, {scope}}}, {m}), {d.args}{args},\n    "
        + " => ".join([*fresh, inner]) + ")"
    )


def propose(bend, run, source, modules, capture, contracts, total):
    """Prove the source side as well if no answer is given."""
    book = proof_paths.inspect(bend, run, source, modules, None)
    kinds = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = [*kinds, *capture.record_pointers, *capture.table_pointers, "dest", "m"]
    kinds.update((n, "Nat") for n in names if n not in kinds)
    target = modules.get("Target.bend")

    def propose_both():
        script = None
        if total and contracts and contracts.calls:
            # Scalar bindings and the record are still visible at each
            # call. Compare the instrumented tree on those same paths.
            book.opaque.add("Semantics_3a_signed__shift")
            script, _ = proof_paths.proof(book, capture, contracts, None, None, staged_draft=True)
        elif total:
            script = totality(book, capture, contracts and contracts.scope["entry"]["requires"])
        return script, target and proof(book, capture, target, names, kinds)

    return proof_paths.bounded(propose_both)
