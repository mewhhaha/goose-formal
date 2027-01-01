"""Propose a proof of a procedure's compiled run, one turn of the runner at a time.

The kernel compares two terms by running both, without sharing. A run
through several callees is too long for one comparison. Here every turn is
a lemma of its own. Its fuel and the code behind it are variables, so the
runner stops by itself after that turn. The lemmas are joined by terms
that are spelled the same, which the kernel accepts without running them.

Nothing here is trusted. A wrong state only makes a lemma fail.
"""

from functools import reduce

from proof_terms import Term, Unsupported, natural, rebuilt, wrap

RUN = "Wasm_3a_procedure__run"
STARTING = ".Wasm_3a_Starting"
CODES = {f".Wasm_3a_{x}" for x in ("Step", "Block", "Loop", "If32", "If64", "IfVoid", "IfElse", "Call")}


def replaced(term, names):
    """Give every listed subterm its name."""
    # Each call can repeat the buffer and the record returned by its
    # predecessor. Keep these shared at every turn of the runner.
    return rebuilt(term, stop=names.get)


def called(state, spelled):
    """The state of a call with its callee's body spelled by a function."""
    if state.name != STARTING:
        return state
    return Term(state.name, (state.args[0], spelled(state.args[1]), *state.args[2:]))


def tails(code):
    """The code directly behind and inside a statement, without a callee's body."""
    inner = code.args[-1:] if code.name == ".Wasm_3a_Call" else code.args
    return [x for x in inner if x.name in CODES]


def extent(code):
    """The number of statements, to list outer code before inner code."""
    return 1 + sum(extent(x) for x in code.args if x.name in CODES)


def ahead_of(code, names):
    """Name the code after a statement. A callee's body has one name or none."""
    if code in names:
        return names[code]
    if code.name == ".Wasm_3a_Call":
        index, arity, body, following = code.args
        return Term(code.name, (index, arity, names.get(body, body), ahead_of(following, names)))
    if code.name not in CODES:
        return code
    return Term(code.name, tuple(ahead_of(x, names) for x in code.args))


def more(fuel, turns):
    """The fuel for some turns more."""
    for _ in range(turns):
        fuel = Term(".Succ", (fuel,))
    return fuel


class Stages:
    # The most turns of one lemma, and the most lemmas.
    stride, limit = 1, 400

    def __init__(self, book, types):
        self.book, self.types = book, types
        self.binders = ", ".join(f"+{n}: {t}" for n, t in types.items())
        self.args = ", ".join(types)
        self.codes, self.unfolded, self.helpers, self.count = {}, {}, [], 0

    def shorten(self, code):
        """The code as the run sees it."""
        return code

    def spell(self, walk):
        """The walk with a name for each piece of code that is still ahead."""
        state, code, plan, rest = walk.args
        return Term(walk.name, (called(state, self.named), self.named(code), plan, self.routes(rest, self.named)))

    def routes(self, rest, spelled):
        routes = []
        while rest.name == ".Con":
            (following, then, under), rest = rest.args[0].args, rest.args[1]
            routes.append(Term(".Wasm_3a_Route", (spelled(following), then, under)))
        return reduce(lambda more, route: Term(".Con", (route, more)), reversed(routes), rest)

    def named(self, code):
        if not code.args:
            return code
        if code not in self.codes:
            self.codes[code] = Term(f"ahead{len(self.codes)}")
        return self.codes[code]

    def standing(self, at, fuel, walk, frame):
        """The run from one turn on, as the lemmas that join the turns name it."""
        return self.run(fuel, self.spell(walk), frame)

    def stated(self, goal, here, value, following, kept):
        """The statement of one turn. The code behind it is a variable."""
        return goal(kept)

    def rewritten(self, goal, here, value, following, kept, code):
        """The statement of one turn with a hole for a piece of code."""
        return goal(kept, {kept[code]: Term("$_")})

    def sooner(self, fuel, left, turns):
        """The fuel before some turns that leave the given fuel."""
        return more(left, turns)

    def turn_proof(self, at, walk, frame, following):
        """Most turns reduce to the following walk by conversion."""
        return "{==}"

    def run(self, fuel, walk, frame):
        depth, record, fields, keys, m, limit = frame
        return Term(RUN, (depth, fuel, walk, record, fields, keys, m, limit))

    def turn(self, walk, frame, stride=1):
        """The value after some turns, with the remaining fuel as a variable."""
        fuel = Term("$fuel")
        for _ in range(stride):
            fuel = wrap("Succ", fuel)
        depth, record, fields, keys, m, limit = map(self.book.unquote, frame)
        value = self.book.invoke(RUN, (depth, fuel, self.book.unquote(walk), record, fields, keys, m, limit))
        return self.book.quote(value)

    def ahead(self, value):
        """The runs that a value still waits for."""
        if value.name == RUN:
            if value.args[1] != Term("$fuel") or value.args[2].name == "Bool.pick":
                raise Unsupported("the run waits for a test: " + value.pretty()[:300])
            return [value]
        if value.name == "Semantics_3a_choose":
            return [run for x in value.args[1:] for run in self.ahead(x)]
        return []

    def prove(self, fuel, walk, frame):
        """A lemma for the run from here. Return its name and the result."""
        if self.count > self.limit or fuel < 1:
            raise Unsupported("the run has too many turns")
        at, self.count = self.count, self.count + 1
        stride, value, runs, (kept, opened, test) = self.leap(fuel, walk, frame)
        for run in runs:
            self.spell(run.args[2])
        # Two arms can reach the same run with the same remaining fuel.
        # The turn substitutes one name for every occurrence of that run.
        # Use its matching proof on each arm so the kernel never has to
        # compare two separately named executions of the whole suffix.
        places, results = {}, {}
        for run in runs:
            if run not in places:
                places[run] = self.count
                results[run] = self.prove(fuel - stride, run.args[2], (run.args[0], *run.args[3:]))
        # The code that the next turns still see is a variable of this one.
        for code in kept:
            self.named(code)
        real = {name: self.codes[code] for code, name in kept.items()}
        one = more(Term("$fuel"), stride)
        variables = "".join(f", +{name.name[1:]}: W.Code" for name in real) + ", +fuel: Nat"

        def goal(kept, names=()):
            start, end = (replaced(x, dict(names)) for x in self.open(walk, value, runs, kept))
            return f"{{{self.run(one, start, frame).pretty()} ==\n   {end.pretty()} : S.Value}}"

        proof, given, hidden = "", "", dict(kept)
        for n, code in enumerate(opened):
            inner = {c: name for c, name in kept.items() if c != code}
            variables += f", same{n}: {{{ahead_of(code, inner).pretty()} == {kept[code].pretty()} : W.Code}}"
            proof += f"%same{n} : {self.rewritten(goal, (at, walk, frame, stride), value, places.items(), hidden, code)}\n  "
            del hidden[code]
            exposed = ahead_of(code, {c: real[name] for c, name in inner.items()})
            given += f", {self.unfolding(code, exposed)}()"
        if test:
            start, end = self.open(walk, value, runs, hidden)
            kind, fits, then, other = test.args[2].args
            parts = [x.pretty() for x in (test.args[0], test.args[1], *test.args[3:])]
            variables += f", fits: {{True{{}} == {fits.pretty()} : Bool}}"
            proof += (f"%fits : {{W.procedure_run({parts[0]},{parts[1]},Bool.pick(W.Walk,_,{then.pretty()},{other.pretty()}),"
                      f"{','.join(parts[2:])}) ==\n   {end.pretty()} : S.Value}}\n  ")
            given += f", fits{at}()"
            closed = replaced(fits, {name: code for name, code in real.items()})
            self.helpers.append(f"def fits{at}() -> {{True{{}} == {closed.pretty()} : Bool}}:\n  {{==}}")
        claim = self.stated(goal, (at, walk, frame, stride), value, places.items(), kept)
        proof += self.turn_proof(at, walk, frame, places.items())
        self.helpers.append(f"def turn{at}({self.binders}{variables}) ->\n  {claim}:\n  {proof}")
        left = self.fuel(fuel - stride)
        following = {run: self.standing(place, left, run.args[2], (run.args[0], *run.args[3:])) for run, place in places.items()}
        middle, result = replaced(value, following), replaced(value, {run: r for run, (_, r) in results.items()})
        proofs = (results[run][0] for run in runs)
        here = self.standing(at, self.sooner(fuel, left, stride), walk, frame)
        step = f"turn{at}({', '.join([*self.types, *(code.pretty() for code in real.values()), left.pretty()])}{given})"
        spoken = self.reached(result)
        spent, now = "", self.standing(at, more(left, stride), walk, frame)
        if now != here:
            # The lemma of this turn spells its fuel in another way than the ones before it.
            hole = self.standing(at, Term("$_"), walk, frame)
            self.helpers.append(f"def spent{at}() -> {{{now.args[-1].pretty()} == {here.args[-1].pretty()} : Nat}}:\n  {{==}}")
            spent = f"%spent{at}() : {{{hole.pretty()} ==\n   {spoken.pretty()} : S.Value}}\n  "
        body = (f"{spent}Equal.trans(S.Value,{now.pretty()},\n    {middle.pretty()},\n    {spoken.pretty()},\n"
                f"    {step},\n    {self.joined(middle, result, proofs)})")
        self.helpers.append(f"def from{at}({self.binders}) ->\n  {{{here.pretty()} ==\n   {spoken.pretty()} : S.Value}}:\n  {body}")
        return f"from{at}({self.args})", result

    def leap(self, fuel, walk, frame):
        """As many turns as the run takes by itself, and what they leave."""
        for stride in range(min(self.stride, fuel), 0, -1):
            value = self.turn(walk, frame, stride)
            try:
                runs, kept = self.ahead(value), {}
                for run in runs:
                    for code in self.following(run.args[2]):
                        kept.setdefault(code, Term(f"$c{len(kept)}"))
                return stride, value, runs, self.view(walk, frame, value, runs, kept, stride)
            except Unsupported:
                if stride == 1:
                    raise
        raise Unsupported("the run has too many turns")

    def reached(self, value):
        return value

    def view(self, walk, frame, value, runs, kept, stride=1):
        """Name the code of this turn, and list the code whose first statement the runner looks at."""
        code, after = walk.args[1], sorted((c for c in kept if c != walk.args[1]), key=extent, reverse=True)
        if not code.args:
            choices = [([], []), (after, after)]
        else:
            choices = [([code], [code]), ([code], []), ([code, *after], [code, *after]), ([code, *after], after)]
            if code in kept:
                choices.insert(0, ([], []))
        if walk.args[0].name == STARTING:
            body = walk.args[0].args[1]
            choices = [([body, *opened], split) for opened, split in choices]
        for opened, split in choices:
            names = dict(kept)
            for tail in [*opened, *(t for c in split for t in tails(c) if t.args)]:
                names.setdefault(tail, Term(f"$c{len(names)}"))
            same, test = self.closed(walk, frame, value, runs, {c: n for c, n in names.items() if c not in opened}, stride)
            if same:
                return names, sorted(opened, key=extent, reverse=True), test
        raise Unsupported("a turn depends on the code behind it")

    def unfolding(self, code, exposed):
        """The equation between a named piece of code and its first statements."""
        key = self.codes[code], exposed
        if key not in self.unfolded:
            self.unfolded[key] = f"open{len(self.unfolded)}"
            self.helpers.append(f"def {self.unfolded[key]}() -> {{{exposed.pretty()} == {key[0].pretty()} : W.Code}}:\n  {{==}}")
        return self.unfolded[key]

    def open(self, walk, value, runs, kept):
        """One turn with variables in place of the code that is kept."""
        after = {run: Term(RUN, (run.args[0], run.args[1], self.behind(run.args[2], kept), *run.args[3:])) for run in runs}
        return self.behind(walk, kept), replaced(value, after)

    def behind(self, walk, kept):
        state, code, plan, rest = walk.args
        rest = self.routes(rest, lambda following: ahead_of(following, kept))
        state = called(state, lambda body: kept.get(body, body))
        return Term(walk.name, (state, ahead_of(code, kept), plan, rest))

    def closed(self, walk, frame, value, runs, kept, stride=1):
        """Whether the turn gives the same without a look at the kept code.

        A call first compares the callee's stack with the limit. Return
        that test as well, since it needs the callee's code.
        """
        start, end = self.open(walk, value, runs, kept)
        found = self.turn(start, frame, stride)
        if found == end:
            return True, None
        if found.name == RUN and found.args[2].name == "Bool.pick":
            _, fits, start, _ = found.args[2].args
            if Term(RUN, (*found.args[:2], start, *found.args[3:])) == end:
                return True, found
        return False, None

    def fuel(self, count):
        return Term("#", (count,))

    def running(self, value):
        return value.name == RUN

    def joined(self, before, after, proofs):
        if before == after:
            return "{==}"
        if self.running(before):
            return next(proofs)
        test, a, b = before.args
        _, c, d = after.args
        yes = self.joined(a, c, proofs)
        no = self.joined(b, d, proofs)
        return f"P.both({','.join(x.pretty() for x in (test, a, c, b, d))},{yes},{no})"

    def following(self, walk):
        """The code that a walk still sees."""
        state, code, plan, rest = walk.args
        found = [code]
        if state.name == STARTING:
            found.append(state.args[1])
        while rest.name == ".Con":
            found.append(rest.args[0].args[0])
            rest = rest.args[1]
        return [piece for piece in found if piece.args]

    def pieces(self, walk):
        found = self.following(walk)
        for piece in found:
            self.named(piece)
        return found

    def definitions(self):
        out = []
        for code, name in sorted(self.codes.items(), key=lambda x: extent(x[0])):
            # Name the tails that are known, so no code is written twice.
            inner = {c: n for c, n in self.codes.items() if c != code}
            out.append(f"def {name.name}() -> W.Code:\n  {ahead_of(code, inner).pretty()}")
        return out


class Named(Stages):
    """The same turns with a name for each walk and each record.

    A record of many tables is long, and every lemma that joins two turns
    would check it several times.
    """

    def __init__(self, book, types):
        super().__init__(book, types)
        self.places, self.results = {}, {}

    def walk_body(self, shape):
        return shape.pretty()

    def place(self, at, fuel, walk, frame, code):
        """The run from this turn on. The function `code` spells each piece of code that is still ahead."""
        depth, record, fields, *rest = frame
        pieces = list(dict.fromkeys(self.pieces(walk)))
        here = tuple(Term(f"${n}") for n in self.types)
        if at not in self.places:
            self.places[at] = f"walk{at}", f"fields{at}"
            names = {piece: Term(f"$x{i}") for i, piece in enumerate(pieces)}
            state, start, plan, routes = walk.args
            shape = Term(walk.name, (called(state, lambda c: names.get(c, c)), names.get(start, start), plan,
                                     self.routes(routes, lambda c: names.get(c, c))))
            binders = self.binders + "".join(f", +{x.name[1:]}: W.Code" for x in names.values())
            self.helpers.append(f"def walk{at}({binders}) -> W.Walk:\n  {self.walk_body(shape)}")
            self.helpers.append(f"def fields{at}({self.binders}) -> W.Slot:\n  {fields.pretty()}")
            run = self.run(Term("$fuel"), Term(f"walk{at}", (*here, *names.values())), (depth, record, Term(f"fields{at}", here), *rest))
            self.helpers.append(f"def at{at}({binders}, +fuel: Nat) -> S.Value:\n  {run.pretty()}")
        return Term(f"at{at}", (*here, *map(code, pieces), fuel))

    def fuel(self, count):
        """The kernel compares two runs at once only when their fuel is spelled alike."""
        return reduce(lambda n, _: Term(".Succ", (n,)), range(count), Term(".Zero"))

    def running(self, value):
        return value.name.startswith("at") and value.name[2:].isdigit()

    def reached(self, value):
        """A name for a result, which every lemma after a turn repeats."""
        if value not in self.results:
            self.results[value] = Term(f"result{len(self.results)}", tuple(Term(f"${n}") for n in self.types))
            self.helpers.append(f"def {self.results[value].name}({self.binders}) -> S.Value:\n  {value.pretty()}")
        return self.results[value]

    def standing(self, at, fuel, walk, frame):
        return self.place(at, fuel, walk, frame, self.named)

    def stated(self, goal, here, value, following, kept):
        at, walk, frame, stride = here
        fuel = Term("$fuel")
        # Code that these turns use up is no variable.
        code = lambda piece: kept.get(piece) or ahead_of(piece, kept)
        start = self.place(at, more(fuel, stride), walk, frame, code)
        after = {run: self.place(place, fuel, run.args[2], (run.args[0], *run.args[3:]), code) for run, place in following}
        return f"{{{start.pretty()} ==\n   {replaced(value, after).pretty()} : S.Value}}"


class Sections(Named):
    """Split a resize at the stretches of instructions between its branches.

    On each arm a Keep can feed a store into the next Keep. Running them
    together repeats the earlier computation at each use, while one lemma
    per turn can take hundreds of lemmas just to discharge the forks.
    """

    def __init__(self, book, types, sharing=None, *, share_leaves=False):
        super().__init__(book, types)
        self.sharing = sharing
        self.leaves = {} if sharing and share_leaves else None

    def place(self, at, fuel, walk, frame, code):
        if self.sharing and at not in self.places:
            # A push leaves nested local updates, repeated by every
            # following resize. Name their shared parts in the statement
            # of the lemma, keeping the evaluator's inputs transparent.
            short = self.sharing.abbreviate
            walk = Term(walk.name, (short(walk.args[0]), *walk.args[1:]))
            frame = (*frame[:2], short(frame[2]), *frame[3:])
        return super().place(at, fuel, walk, frame, code)

    def boundary(self, state, plan):
        if (state.name != ".Wasm_3a_Active" or state.args[0].name != ".Wasm_3a_Run"
                or plan.name != ".Wasm_3a_Keep"):
            return False
        if self.sharing:
            # With a push and a resize, each earlier branch reaches
            # its own final stores. Group them into the preceding
            # lemma unless the next instruction starts a new resize.
            return (plan.args[1] != Term(".Wasm_3a_Arrived")
                    or state.args[1].name in (".Wasm_3a_Growing", ".Wasm_3a_Fitting"))
        # A single instruction often just closes a block.
        return plan.args[0] != Term("#", (1,))

    def leap(self, fuel, walk, frame):
        def starts(run):
            if run.args[2].name != ".Wasm_3a_Walk":
                raise Unsupported("a procedure section waits for a walk")
            state, _, plan, _ = run.args[2].args
            return self.boundary(state, plan)

        # A long chain of calls has few useful resize boundaries.
        # With a larger stride, cut it at a fixed number of turns
        # on every arm. Never step past the remaining fuel.
        first = min(self.stride, fuel)
        value = self.turn(walk, frame, first)
        for stride in range(first, fuel + 1):
            runs = self.ahead(value)
            if not runs or any(map(starts, runs)) or self.stride > 1 or stride == fuel:
                # All arms stop with the same remaining fuel. The turn
                # lemma leaves it variable and keeps the code concrete.
                if not runs and self.leaves is not None:
                    # Each final answer can mention every previous call
                    # many times. Keep the abbreviated answer in the
                    # turn and its joins. The path search needs the
                    # original value, including any branch tests.
                    self.sharing.count(value)
                    short = self.sharing.abbreviate(value)
                    if self.leaves.setdefault(short, value) != value:
                        raise Unsupported("two different answers shared a name")
                    value = short
                return stride, value, runs, ({}, [], None)
            value = replaced(value, {r: self.turn(r.args[2], (r.args[0], *r.args[3:])) for r in runs})

    def stated(self, goal, here, value, following, kept):
        return super().stated(goal, here, value, following, self.codes)

    def prove(self, fuel, walk, frame):
        if self.count == 0:
            self.initial = fuel
        if self.sharing:
            self.sharing.count(walk.args[0])
            self.sharing.count(frame[2])
        proof, value = super().prove(fuel, walk, frame)
        # A later section has already proved its result. Only the name
        # needs to appear in each arm that leads to it.
        return proof, self.reached(value)

    def reached(self, value):
        return value if value in self.results.values() else super().reached(value)

    def expand(self, result):
        """Recover the symbolic result without running the procedure a second time."""
        values = {}
        for value, name in self.results.items():
            values[name] = replaced(value, values)
        return replaced(values[result], self.leaves) if self.leaves else values[result]

    def fuel(self, count):
        # The initial fuel also occurs in the final, unabbreviated join.
        # Keep its spelling identical there and in the first lemma.
        return super().fuel(count) if count == self.initial else Term("#", (count,))

    def sooner(self, fuel, left, turns):
        return self.fuel(fuel)


# W.run on a single outer block. Keep the actual allowance and the
# handling of a jump to that block's exit, including the final End.
BLOCK_RUN = """def begin(+ls: W.Locals) -> W.Flow:
  W.Run{ls, W.EmptyStack{}, W.prepare(ls,W.initial(W.get(ls,0n)))}

def follow(code: W.Code, f: W.Flow, m: Nat, k: Nat) -> S.Value:
  W.observe(W.leave(W.limited_in(code,f,m,10n,k)))

def opened(+c: W.Code, +inner: W.Code, +ls: W.Locals, +m: Nat,
           same: {W.Block{inner,W.End{}} == c : W.Code}) ->
  {W.run(c,ls,m) == follow(inner,begin(ls),m,W.allowance(c)) : S.Value}:
  %same : {W.run(_,ls,m) == follow(inner,begin(ls),m,W.allowance(_)) : S.Value}
  +k = W.allowance(W.Block{inner,W.End{}})
  +f = W.leave(W.limited_in(inner,begin(ls),m,10n,k))
  %F.end_limit(f,m,k,10n) : {W.observe(W.limited_in(W.End{},f,m,10n,k)) == W.observe(_) : S.Value}
  {==}

def selecting(+test: S.Value, +a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value,
              left: {a == x : S.Value}, right: {b == y : S.Value}) ->
  {S.choose(test,a,b) == S.choose(test,x,y) : S.Value}:
  %left : {S.choose(test,a,b) == S.choose(test,_,y) : S.Value}
  %right : {S.choose(test,a,b) == S.choose(test,a,_) : S.Value}
  {==}"""


class BlockRuns:
    """Split an ordinary W.run at the end of each conditional update.

    The kernel would otherwise execute the whole remaining program
    on every arm, even the ones the source proof proves unreachable.
    Record a distinct next step for each distinct machine state. The
    guesses here are checked against projections of Target.code().
    """

    @classmethod
    def split(cls, book, code, initial, modulus):
        """Leave other code shapes to the ordinary run proof."""
        top = book.quote(code)
        if top.name == ".Wasm_3a_Block" and top.args[1] == Term(".Wasm_3a_End"):
            return cls(book, code, initial, modulus, top.args[0])

    def __init__(self, book, code, initial, modulus, tail):
        self.book = book
        end, items, cuts = Term(".Wasm_3a_End"), [], []
        while tail.name in CODES:
            items.append(tail)
            if tail.name == ".Wasm_3a_Block":
                cuts.append(len(items))
            tail = tail.args[-1]
        if tail != end:
            raise Unsupported("expected a complete block")

        budget = book.invoke("Wasm_3a_allowance", (code,))
        receiver = book.invoke("Wasm_3a_get", (initial, natural(0)))
        state = book.invoke("Wasm_3a_prepare", (initial, book.invoke("Wasm_3a_initial", (receiver,))))
        first = wrap("Wasm_3a_Run", initial, wrap("Wasm_3a_EmptyStack"), state)
        incoming, start, self.sections = [book.quote(first)], 0, []
        # Keep the last update with the return that observes its effects.
        for stop in [*cuts[:-1], len(items)]:
            fragment = end
            for op in reversed(items[start:stop]):
                fragment = Term(op.name, (*op.args[:-1], fragment))
            body = book.unquote(fragment)
            outgoing, branches = {}, []
            for flow in incoming:
                work = body, book.unquote(flow), modulus, natural(10), budget
                reached = book.invoke("Wasm_3a_limited__in", work)
                tree = self.observe(reached, outgoing if stop < len(items) else None)
                branches.append((flow, tree))
            self.sections.append((start, stop, branches))
            incoming, start = outgoing, stop

        self.results = [{}]
        for _, _, branches in reversed(self.sections):
            self.results.insert(0, {Term(f"resume{i}"): replaced(tree, self.results[0])
                                    for i, (_, tree) in enumerate(branches)})
        self.value = self.results[0][Term("resume0")]

    def observe(self, flow, outgoing):
        """Only a live Run can reach a later section. Never force a dead arm."""
        book = self.book
        flow = book.data(flow)
        tag = book.force(flow.first)
        if tag == ".Wasm_3a_Fork":
            guard = book.data(flow.rest)
            test = book.quote(guard.first)
            left = book.data(guard.rest)
            right = book.data(left.rest)
            if test.name in (".True", ".False"):
                return self.observe(left.first if test.name == ".True" else right.first, outgoing)
            bit = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (test,)),))
            return Term("Semantics_3a_choose", (bit, self.observe(left.first, outgoing),
                                               self.observe(right.first, outgoing)))
        if tag == ".Wasm_3a_Run" and outgoing is not None:
            place = outgoing.setdefault(book.quote(flow), len(outgoing))
            return Term(f"resume{place}")
        return book.quote(book.invoke("Wasm_3a_observe", (book.invoke("Wasm_3a_leave", (flow,)),)))

    def join(self, machine, vs, names, normalize, agreement):
        """Instantiate every symbolic tail with the actual rest of the code."""
        args = ", ".join(machine.params)
        binders = ", ".join(f"+{n}: {t}" for n, t in machine.params.items())
        inputs = f"Target.inputs({', '.join(vs)})"
        initial = f"begin({inputs})"
        steps, joins = [], []
        machine.helpers.append(BLOCK_RUN)

        def follow(code, flow):
            return f"follow({code}, {flow}, m, W.allowance(Target.code()))"

        def value(t):
            return machine.render(normalize(t))

        def routes(t, later):
            """The observations at a cut, their final values, and the proof relating them."""
            result = value(replaced(t, later))
            if t in later:
                flow, proof = resumes[t]
                return follow("NEXTCODE", flow), result, proof
            if t.name == "Semantics_3a_choose":
                test, yes, no = t.args
                guard = value(test)
                a, x, left = routes(yes, later)
                b, y, right = routes(no, later)
                term = f"selecting({guard},{a},{b},{x},{y},{left},{right})"
                return f"S.choose({guard},{a},{b})", result, term
            return result, result, "{==}"

        for i, (start, stop, branches) in enumerate(self.sections):
            machine.helpers.append(f"def suffix{i}() -> W.Code:\n  A.after({start}n,A.body(Target.code()))")
            current, following = f"suffix{i}()", f"suffix{i+1}()"
            later = self.results[i+1]
            if later:
                resumes = {Term(f"resume{j}"): (machine.render(flow), f"runsPart{i+1}_{j}({args})")
                           for j, (flow, _) in enumerate(self.sections[i+1][2])}
            for j, (flow, tree) in enumerate(branches):
                origin = machine.render(flow) if i else initial
                left = follow(current, origin)
                right = value(self.results[i][Term(f"resume{j}")])
                title = f"def runsPart{i}_{j}({binders}) ->\n  {{{left} == {right} : S.Value}}:"
                if not later:
                    steps.append(title + "\n  {==}")
                    continue
                # Expose one instruction of the next suffix so dispatch
                # distributes over forks. Its tail stays a variable,
                # stopping the interpreter exactly at the next state.
                prefix = f"A.take({stop-start+1}n,{current},tail)"
                cut = f"A.take(1n,{following},tail)"
                choice, _, proof = routes(tree, later)
                middle = choice.replace("NEXTCODE", following)
                name = f"runsStage{i}_{j}"
                steps.append(f"""def {name}({binders}, +tail: W.Code,
                 before: {{{prefix} == {current} : W.Code}},
                 after: {{{cut} == {following} : W.Code}}) ->
  {{{left} == {middle} : S.Value}}:
  %after : {{{left} == {choice.replace('NEXTCODE', '_')} : S.Value}}
  %before : {{{follow('_', origin)} == {choice.replace('NEXTCODE', cut)} : S.Value}}
  {{==}}""")
                joins.append(title + f"""
  Equal.trans(S.Value,{left},{middle},{right},
    {name}({args},A.after(1n,{following}),{{==}},{{==}}),
    {proof.replace('NEXTCODE', following)})""")
        machine.helpers.extend(steps)
        machine.helpers.extend(reversed(joins))
        body = f"W.run(Target.code(), {inputs}, m)"
        source = f"G.eval(C.tree(), C.inputs({', '.join(names)}), S.Modulo{{m}})"
        middle = follow("suffix0()", initial)
        return f"""Equal.trans(S.Value,{body},{middle},{source},
    opened(Target.code(),suffix0(),{inputs},m,{{==}}),
    Equal.trans(S.Value,{middle},{value(self.value)},{source},
      runsPart0_0({args}),{agreement}))"""
