"""Propose a proof of a procedure that calls many writers by their own proofs.

The question to each of them holds every byte before it, and its answer
holds all bytes so far. Written out, the proof doubles with each call, and
the kernel runs the earlier calls again for every use of their bytes. Here
each answer gets a name, on both sides, so that every step looks at one
call only.

Nothing here is trusted. A wrong name only makes a lemma fail.
"""

from proof_callees import exchanged, grouped, subterms
from proof_stages import Named, extent
from proof_terms import Term

BYTES = "Semantics_3a_answer__bytes"
# With fewer calls one comparison of the whole run is shorter.
MANY = 3


def applies(value):
    """Whether a result holds the answers of many calls."""
    return sum(t.name == BYTES for t in subterms(value)) > MANY


class Answered(Named):
    """The turns of a run with a name for each answer."""

    # A longer stretch makes the kernel repeat work.
    stride = 6
    limit = 2000

    def __init__(self, book, types):
        super().__init__(book, types)
        self.names, self.folded, self.regrouped, self.lemmas = {}, {}, {}, []
        self.fuels, self.texts, self.compared = set(), {}, {}
        self.here = tuple(Term(f"${n}") for n in types)

    def fold(self, value):
        """The value with a name for every answer. Inner answers come first, so a name only mentions other names."""
        found = self.folded.get(value)
        if found is None:
            found = value
            if value.name != "#" and value.args:
                args = tuple(map(self.fold, value.args))
                if any(x is not y for x, y in zip(args, value.args)):
                    found = Term(value.name, args)
                if value.name == BYTES:
                    found = self.answer(found)
            self.folded[value] = found
        return found

    def answer(self, body):
        if body not in self.names:
            name = f"answer{len(self.names)}"
            self.book.opaque.add(name)
            self.names[body] = Term(name, self.here)
        return self.names[body]

    def place(self, at, fuel, walk, frame, code):
        """The run from this turn on. The texts of the module stay the same, so they have one name."""
        locals_ = next((t for t in subterms(walk.args[0]) if t.name == ".Wasm_3a_ImageAt"), None)
        if locals_:
            if locals_ not in self.texts:
                self.texts[locals_] = Term(f"texts{len(self.texts)}", self.here)
                self.helpers.append(f"def {self.texts[locals_].name}({self.binders}) -> W.Locals:\n  {locals_.pretty()}")
            state, *rest = walk.args
            walk = Term(walk.name, (exchanged(state, {locals_: self.texts[locals_]}), *rest))
        return super().place(at, fuel, walk, frame, code)

    def turn(self, walk, frame, stride=1):
        return self.fold(super().turn(walk, frame, stride))

    def view(self, walk, frame, value, runs, kept, stride=1):
        """Also name the code that these turns use up, since the kernel only takes runs for the same that are spelled alike."""
        names, opened, test = super().view(walk, frame, value, runs, kept, stride)
        used = [piece for piece in self.following(walk) if piece not in names]
        for piece in dict.fromkeys(used):
            names[piece] = Term(f"$c{len(names)}")
            opened.append(piece)
        return names, sorted(opened, key=extent, reverse=True), test

    def rewritten(self, goal, here, value, following, kept, code):
        return self.stated(goal, here, value, following, {**kept, code: Term("$_")})

    def fuel(self, count):
        """A name for the fuel. Written out, it is longer than everything else in a lemma."""
        self.fuels.add(count)
        return Term(f"left{count}")

    def sooner(self, fuel, left, turns):
        return self.fuel(fuel)

    def answers(self):
        """The definitions of the names."""
        fuels, before = [], None
        for count in sorted(self.fuels):
            less = f"{count}n" if before is None else "1n+" * (count - before) + f"left{before}()"
            fuels.append(f"def left{count}() -> Nat:\n  {less}")
            before = count
        return fuels + [f"def {name.name}({self.binders}) -> List<&2,Nat>:\n  {body.pretty()}" for body, name in self.names.items()]

    def matched(self, value):
        """The value with adjacent spelled bytes in one part, also inside its answers.

        Return the steps that lead to it as well: a lemma, and the value with
        a hole at the place that it changes.
        """
        steps = []
        for name in [t for t in subterms(value) if t.name.startswith("answer") and t in self.bodies()]:
            after, lemma = self.regroup(name)
            if after != name:
                steps.append((f"{lemma}({self.args})", exchanged(value, {name: Term("$_")})))
                value = exchanged(value, {name: after})
        value, more = grouped(value)
        return value, steps + more

    def same(self, left, right):
        """Whether two values are the same once their names are written out. A case can put a number into a name."""
        pair = left, right
        if left == right:
            return True
        if pair not in self.compared:
            self.compared[pair] = False
            bodies = {name.name: body for body, name in self.names.items()} if "answer" in (left.name + right.name) else {}
            if left.name == right.name and len(left.args) == len(right.args) and left.name != "#" and all(map(self.same, left.args, right.args)):
                self.compared[pair] = True
            elif left.name in bodies or right.name in bodies:
                self.compared[pair] = self.same(*(exchanged(bodies[x.name], dict(zip(self.here, x.args))) if x.name in bodies else x
                                                  for x in pair))
        return self.compared[pair]

    def bodies(self):
        return {name: body for body, name in self.names.items()}

    def regroup(self, name):
        """The answer to the same question with its spelled bytes in one part, and the lemma for it."""
        if name not in self.regrouped:
            body, steps = self.matched(self.bodies()[name])
            after, lemma = self.answer(body), "regrouped" + name.name.removeprefix("answer")
            if after != name:
                equal = lambda x: f"{{{after.pretty()} ==\n   {x.pretty()} : List<&2,Nat>}}"
                rewrites = "".join(f"  %{step} :\n    {equal(motive)}\n" for step, motive in steps)
                self.lemmas.append(f"def {lemma}({self.binders}) ->\n  {equal(name)}:\n{rewrites}  {{==}}")
            self.regrouped[name] = after, lemma
        return self.regrouped[name]

    def agree(self, left, right, settle):
        """A proof that two values are the same once their bytes are grouped alike. `settle` proves what is left."""
        (first, ahead), (second, behind) = self.matched(left), self.matched(right)
        equal = lambda x, y: f"{{{x.pretty()} ==\n    {y.pretty()} : S.Value}}"
        rewrites = [f"%{step} :\n    {equal(motive, right)}" for step, motive in ahead]
        rewrites += [f"%{step} :\n    {equal(first, motive)}" for step, motive in behind]
        return "\n  ".join([*rewrites, "{==}" if first == second else settle(first, second)])
