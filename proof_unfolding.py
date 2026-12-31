"""Prove what the loops of a source tree unfold to, one binding at a time.

The kernel copies the values of all earlier locals with each binding when it
unfolds a whole tree. The laws in src/Unfolding.bend take one step each. The
value of a local is a variable in what follows, unless it only names another.
"""

import re

from proof_recursion import Text, var, variables
from proof_terms import Term, Unsupported

LET, BIND = ".Goose_3a_Let", ".Goose_3a_Bind"
WRAPPERS = {".Goose_3a_Block": "block", ".Goose_3a_Return": "returned", ".Goose_3a_Share": "shared",
            ".Goose_3a_Not": "inverted", ".Goose_3a_Settle": "settled"}


class ChangedLimit(Unsupported):
    """The limit of a loop depends on a local that stands for any value."""


def number(term):
    if term.name != "#":
        raise Unsupported("a slot without a number")
    return term.args[0]


class Unfolding:
    def __init__(self, name, params, normal, show, shared=None):
        self.name, self.types = name, dict(params)
        self.normal, self.show = normal, show
        self.shared = shared
        self.definitions = []

    def looked(self, env, slot):
        while env.name == BIND:
            if number(env.args[0]) == slot:
                return env.args[1]
            env = env.args[2]
        raise Unsupported("a local without a value")

    def record(self, value, env):
        """The fields of a changed record, if they are known. A loop behind the change can depend on one of its tables."""
        known = self.normal(Term("Goose_3a_sizing", (value, env)))
        return known if known.name == ".Semantics_3a_Good" and known.args[0].name == ".Semantics_3a_Field" else None

    def lemma(self, tree, env, to):
        """A call of the law that `tree` unfolds to `to` with the locals in `env`."""
        proof = self.step(tree, env, to)
        free = variables(tree) | variables(env) | variables(to)
        used = [p for p in self.types if p in free]
        formal = ", ".join(f"+{p}: {self.types[p]}" for p in used)
        goal = (f"({formal}) ->\n  {{Unfold.unfold({self.show(tree)},{self.show(env)}) =="
                f" {self.show(to)} : G.Expr}}")
        key = (tuple(self.types.items()), tree, env, to, goal) if self.shared is not None else None
        if self.shared and key in self.shared:
            fn = self.shared[key]
        else:
            fn = f"{self.name}_unfold{len(self.definitions)}"
            self.definitions.append((key, fn, f"def {fn}{goal}:\n  {proof}\n"))
        return lambda **values: f"{fn}({', '.join(values.get(p, p) for p in used)})"

    def law(self, name, terms, *proofs):
        return f"Unfold.{name}({', '.join([*map(self.show, terms), *proofs])})"

    def step(self, tree, env, to):
        if tree == to:
            return "{==}"
        same = tree.name == to.name and len(tree.args) == len(to.args)
        if tree.name == LET and same:
            slot, first, rest = tree.args
            _, value, after = to.args
            begun = self.lemma(first, env, value)()
            if rest == after or self.normal(Term("Goose_3a_needs__expansion", (rest, Term(".False")))) == Term(".False"):
                return self.law("let_last", (slot, first, rest, env, value, after), "{==}", begun, self.lemma(rest, env, after)())
            if value.name == ".Goose_3a_Name":
                known = self.looked(env, number(value.args[0]))
                then = self.lemma(rest, Term(BIND, (slot, known, env)), after)()
            elif known := self.record(value, env):
                then = self.lemma(rest, Term(BIND, (slot, known, env)), after)()
            else:
                # Only the size of a table or a slice matters, and this local is neither.
                local = f"v{sum(t == 'S.Value' for t in self.types.values())}"
                known = Term("Goose_3a_sizing", (value, env))
                self.types[local], done = "S.Value", len(self.definitions)
                try:
                    then = self.lemma(rest, Term(BIND, (slot, Term("$" + local), env)), after)(**{local: self.show(known)})
                    del self.types[local]
                except ChangedLimit:
                    # The local is a record with a field that a test still decides.
                    del self.types[local], self.definitions[done:]
                    known = self.normal(known)
                    then = self.lemma(rest, Term(BIND, (slot, known, env)), after)()
            return self.law("let_scope", (slot, first, rest, env, value, after, known), "{==}", begun, "{==}", then)
        if tree.name == ".Goose_3a_If" and same:
            proofs = [self.lemma(a, env, b)() for a, b in zip(tree.args, to.args)]
            return self.law("branch", (*tree.args, env, *to.args), *proofs)
        if tree.name == ".Goose_3a_Binary" and same:
            (op, *parts), values = tree.args, to.args[1:]
            return self.law("combined", (op, *parts, env, *values), *(self.lemma(a, env, b)() for a, b in zip(parts, values)))
        if tree.name in (".Goose_3a_Pair", ".Goose_3a_Column") and same:
            law = "paired" if tree.name == ".Goose_3a_Pair" else "column"
            return self.law(law, (*tree.args, env, *to.args), *(self.lemma(a, env, b)() for a, b in zip(tree.args, to.args)))
        if tree.name in WRAPPERS and same:
            return self.law(WRAPPERS[tree.name], (*tree.args, env, *to.args), self.lemma(tree.args[0], env, to.args[0])())
        if tree.name == ".Goose_3a_Update" and same:
            body = tree.args[2]
            return self.law("updated", (*tree.args, env, to.args[2]), self.lemma(body, env, to.args[2])())
        if tree.name == ".Goose_3a_Call" and same:
            index, body = tree.args
            return self.law("called", (index, body, env, to.args[1]), self.lemma(body, env, to.args[1])())
        if to.name == ".Goose_3a_Expanded" and to.args[0].name == "Goose_3a_descend" and \
                tree.name in (".Goose_3a_LimitedRows", ".Goose_3a_Across"):
            size, _, after = to.args[0].args
            *slots, body = tree.args
            extent = self.looked(env, number(slots[0]))
            if len(slots) == 2:
                extent = Term("Semantics_3a_member", (extent, slots[1]))
            if self.normal(Term("Semantics_3a_visits", (extent,))) != size:
                raise ChangedLimit("a loop whose limit depends on a changed local")
            return self.law("rows" if len(slots) == 2 else "elements", (*slots, body, env, after, size), "{==}",
                            self.lemma(body, env, after)())
        if tree.name in (".Goose_3a_Loop", ".Goose_3a_Rounds"):
            return "{==}"  # A number in the tree limits the rounds, whatever the locals hold.
        raise Unsupported(f"no law that unfolds {tree.name}")


def expanded(name, params, tree, env, to, normal, show, *, shared=None):
    """The laws up to `name`, which says what G.prepare makes of the captured tree."""
    steps = Unfolding(name, params, normal, show, shared)
    whole, inputs = normal(tree), normal(env)
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    # A caller with only entry walks can have many locals in its
    # source but no loop there for G.prepare to expand.
    if whole == to:
        return [f"def {name}({formal}) ->\n"
                f"  {{G.prepare({show(tree)},{show(env)}) == {show(to)} : G.Expr}}:\n  {{==}}"]
    proof = steps.lemma(whole, inputs, to)()
    if shared is not None:
        # A changed limit can discard a speculative branch. Share only
        # declarations that survived the complete, successful expansion.
        shared.update((key, fn) for key, fn, _ in steps.definitions)
    return [*(text for _, _, text in steps.definitions), f"def {name}({formal}) ->\n"
            f"  {{G.prepare({show(tree)},{show(env)}) == {show(to)} : G.Expr}}:\n"
            f"  Unfold.start({show(whole)},{show(tree)},{show(inputs)},{show(env)},{show(to)},{{==}},{{==}},{{==}},{proof})"]


INSIDE = {".Goose_3a_Block": "in_block", ".Goose_3a_Return": "in_return", ".Goose_3a_Share": "in_share",
          ".Goose_3a_Call": "in_call"}


def calls_first(tree):
    """Whether a tree is a call, or its first local without a known value is one."""
    while tree.name in INSIDE and tree.name != ".Goose_3a_Call":
        tree = tree.args[0]
    return tree.name == ".Goose_3a_Call" or tree.name == LET and calls_first(tree.args[1])


class Shared:
    """Give repeated parts of a large generated proof names within their original scope."""

    def __init__(self, name, *, closed=()):
        self.name = name
        self.parts = {}
        self.closed = closed
        self.visible = set()

    def record(self, text, kind, scope):
        # A printer can replace a whole loop body by its parameter.
        # Only save closed values or terms over the available names.
        if len(text) > 110 and "=>" not in text and text not in self.parts:
            words = set(re.findall(r"(?<![\w.])([a-z]\w*)(?![.(\w])", text))
            if words <= scope.keys():
                self.parts[text] = kind, {x: t for x, t in scope.items() if x in words}

    def compact(self, proof):
        # Work from the outside in. An inner term also occurs in the
        # definitions already made, so name it before those definitions.
        for i, text in enumerate(sorted(self.parts, key=len, reverse=True)):
            if text in self.visible:
                continue
            kind, used = self.parts[text]
            name = f"{self.name}_scope{i}"
            head = ", ".join(f"+{x}: {t}" for x, t in used.items())
            call = f"{name}({', '.join(used)})"
            definition = f"def {name}({head}) -> {kind}:\n  {text}\n\n"
            if proof.count(text) * (len(text) - len(call)) > len(definition):
                at = proof.rfind("\ndef ", 0, proof.index(text)) + 1
                proof = proof[:at] + definition + proof[at:].replace(text, call)
        return proof


class Running:
    """Say what a tree with its loops as variables runs to, one local or branch at a time.

    The kernel writes out the value of a strict local at each of its uses, and
    runs it again at each. Here what follows a local is checked for any value.
    """

    # A value with fewer characters needs no parts.
    SMALL = 1000
    share = False

    def __init__(self, name, params, policy, normal, show, compact=False):
        self.name, self.types, self.policy = name, dict(params), policy
        self.shared = Shared(name) if compact else None
        self.normal, self.render = normal, show
        self.definitions = []

    def show(self, term):
        text = self.render(term)
        # Leave each Bind visible. Naming the environment here would
        # force execution when a continuation expects that same Bind.
        if self.shared and term.name in (LET, ".Goose_3a_If", ".Goose_3a_Block", ".Goose_3a_Return"):
            self.shared.record(text, "G.Expr", self.types)
        return text

    def formal(self):
        return ", ".join(f"+{p}: {t}" for p, t in self.types.items())

    def define(self, word, text):
        """Name a value or a check for the locals that are known here."""
        name = f"{self.name}_{word}{len(self.definitions)}"
        self.definitions.append(f"def {name}({self.formal()}) -> {text}")
        return f"{name}({', '.join(self.types)})"

    def value(self, tree, env):
        return self.normal(Term("Goose_3a_execute", (tree, env, self.policy)))

    def law(self, word, terms, *rest):
        return f"Unfold.{word}({', '.join([*map(self.show, terms), *rest])})"

    def leaf(self, left, goal):
        return self.define("part", f"\n  {{{left} == {goal} : S.Value}}:\n  {{==}}")

    def named(self, tree, env):
        """The name of the value of a tree, and the proof that the tree runs to it."""
        text = self.show(self.value(tree, env))
        if len(text) < self.SMALL:
            return text, "{==}"
        name = self.define("value", f"S.Value:\n  {text}")
        return name, self.step(tree, env, name)

    def local(self):
        """The variable for the value of the next local."""
        return f"w{sum(t == 'S.Value' for t in self.types.values())}"

    def after(self, slot, rest, env, value):
        """What follows a local, checked for any value of it and then used for the given one."""
        local = self.local()
        self.types[local] = "S.Value"
        env = Term(BIND, (slot, Term("$" + local), env))
        text, proof = self.named(rest, env)
        if "$" not in text and proof == "{==}":
            text = self.define("value", f"S.Value:\n  {text}")
        run = self.show(Term("Goose_3a_execute", (rest, env, self.policy)))
        check = self.define("after", f"\n  {{{run} == {text} : S.Value}}:\n  {proof}")
        del self.types[local]
        return tuple(x.replace(f", {local})", f", {value})") for x in (text, check))

    def spelled(self, tree):
        """A tree with its outermost part written out, whether or not it has a name."""
        return f"G.{tree.name.split('_3a_')[1]}{{{', '.join(map(self.show, tree.args))}}}"

    def written(self, tree, env, seen=None):
        """The value of a tree, in which the value of each local stands once, and the proof that the tree runs to it.

        `seen` is the text of the tree and the locals in the goal. The kernel runs
        both sides if the proof spells them in another way, so a law changes it.
        """
        text, proof, opened = self.parts(tree, env)
        if self.share and len(text) > 250:
            # Each enclosing binding mentions its whole continuation.
            text = self.define("held", f"S.Value:\n  {text}")
        mine = self.spelled(tree) if opened else self.show(tree), self.show(env)
        if seen and any(x.replace(" ", "") != y.replace(" ", "") for x, y in zip(seen, mine)):
            proof = f"Unfold.spelled({', '.join([*seen, *mine, self.show(self.policy), text, '{==}', '{==}', proof])})"
        if self.shared:
            self.shared.record(text, "S.Value", self.types)
        return text, proof

    def parts(self, tree, env):
        """The same with whether the proof opens the tree."""
        here = self.show(env)
        if tree.name in INSIDE:
            text, proof = self.written(tree.args[-1], env, (self.show(tree.args[-1]), here))
            return text, self.law(INSIDE[tree.name], (*tree.args, env, self.policy), text, proof), True
        if tree.name == LET:
            slot, first, rest = tree.args
            value = self.value(first, env)
            bound = lambda x: (self.show(rest), f"G.Bind{{{self.show(slot)}, {x}, {here}}}")
            if value.name == ".Semantics_3a_Good":
                text, proof = self.written(rest, Term(BIND, (slot, value, env)), bound(f"S.Good{{{self.show(value.args[0])}}}"))
                return text, self.law("let_good", (slot, first, rest, env, self.policy, value.args[0]), text, "{==}", proof), True
            before, begun = self.written(first, env, (self.show(first), here))
            local = self.local()
            self.types[local] = "S.Value"
            text, proof = self.written(rest, Term(BIND, (slot, Term("$" + local), env)), bound(local))
            del self.types[local]
            waits = self.normal(Term("Goose_3a_replaces", (slot, first))) == Term(".True")
            law, join = ("let_chained", "S.chain") if waits else ("let_bound", "S.bind")
            after = f"+{local} => {text}"
            return f"{join}({before}, {after})", self.law(law, (slot, first, rest, env, self.policy), before, after, "{==}", begun,
                                                          f"+{local} => {proof}"), True
        if tree.name == ".Goose_3a_If":
            texts, proofs = zip(*(self.written(x, env, (self.show(x), here)) for x in tree.args))
            text = f"S.choose({', '.join(texts)})"
            return text, self.law("chosen", (*tree.args, env, self.policy), *texts, text, *proofs, "{==}"), True
        text = self.show(self.value(tree, env))
        return text, self.leaf(self.show(Term("Goose_3a_execute", (tree, env, self.policy))), text), False

    def step(self, tree, env, goal):
        if tree.name in INSIDE:
            return self.law(INSIDE[tree.name], (*tree.args, env, self.policy), goal, self.step(tree.args[-1], env, goal))
        if tree.name == LET:
            slot, first, rest = tree.args
            value = self.value(first, env)
            if value.name == ".Semantics_3a_Good":
                then = self.step(rest, Term(BIND, (slot, value, env)), goal)
                return self.law("let_good", (slot, first, rest, env, self.policy, value.args[0]), goal, "{==}", then)
            name, proof = self.named(first, env)
            if self.normal(Term("Goose_3a_replaces", (slot, first))) == Term(".True"):
                body = f"+v => G.execute({self.show(rest)},G.Bind{{{self.show(slot)},v,{self.show(env)}}},{self.show(self.policy)})"
                return self.law("let_open", (slot, first, rest, env, self.policy), name, goal, proof,
                                self.leaf(f"S.stage(True{{}},{name},{body})", goal))
            after, then = self.after(slot, rest, env, name)
            return self.law("let_strict", (slot, first, rest, env, self.policy), name, after, goal, "{==}", proof, then,
                            self.leaf(f"S.seq({name},{after})", goal))
        if tree.name == ".Goose_3a_If":
            parts = [self.named(x, env) for x in tree.args]
            names = [name for name, _ in parts]
            return self.law("chosen", (*tree.args, env, self.policy), *names, goal, *(proof for _, proof in parts),
                            self.leaf(f"S.choose({', '.join(names)})", goal))
        return self.leaf(self.show(Term("Goose_3a_execute", (tree, env, self.policy))), goal)


def reached(name, params, tree, inputs, policy, to, normal, show, named=False, once=False, *, share=False, compact=False):
    """The laws up to `name`, which says that a tree with its loops as variables runs to `to`.

    With `once`, the tree runs to a value that holds the value of each local
    once, however often the tree reads it, and only that value is compared with `to`.
    With `named`, the statement names the tree and its value. A caller that puts
    programs in place of the loops then compares two names. BendTT would
    otherwise run both sides with those programs. In compact mode, names
    for repeated expressions and values are introduced after the search.
    """
    run = Running(name, params, policy, normal, show, compact)
    env = normal(inputs)
    if not once:
        goal = run.define("end", f"S.Value:\n  {to}")
        proof = run.law("entered", (tree, inputs, env, policy), goal, "{==}", run.step(tree, env, goal))
    if named and not once:
        whole = Term(f"{name}_start", tuple(map(var, params)))
        opened = show(tree)
        named_run = lambda t: f"G.execute({t},{show(inputs)},{show(policy)})"
        return [f"def {name}_start({run.formal()}) -> G.Expr:\n  {opened}", *run.definitions,
                f"def {name}({run.formal()}) ->\n  {{{named_run(show(whole))} == {goal} : S.Value}}:\n"
                f"  %Equal.sym(G.Expr,{show(whole)},{opened},{{==}}) : {{{named_run('_')} == {goal} : S.Value}}\n  {proof}"]
    begun = show(Term("Goose_3a_execute", (tree, inputs, policy)))
    if once:
        helpers = []
        if share:
            # Give each new local a name in the scope that binds it.
            # Retain both the tree and its environment as written in
            # the caller's goal, so G.execute does not run to compare them.
            printed = Text(run.types, name + "_scope")
            printed.LONG = 80
            printed.lighten()
            printed.names[tree] = show(tree)
            printed.names[inputs] = show(inputs)
            run.show, helpers, run.share = printed.show, printed.definitions, True
        text, proof = run.written(tree, env, (run.show(tree), run.show(env)))
        proof = run.law("entered", (tree, inputs, env, policy), text, "{==}", proof)
        apart = f"def {name}_apart({run.formal()}) ->\n  {{{begun} == {text} : S.Value}}:\n  {proof}"
        if named:
            # Give the specialized caller a term which still contains
            # the abstract program in exactly this form.
            args = ", ".join(params)
            start = f"{name}_start({args})"
            run_at = lambda t: f"G.execute({t},{show(inputs)},{show(policy)})"
            program = f"def {name}_start({run.formal()}) -> G.Expr:\n  {show(tree)}"
            join = (f"def {name}({run.formal()}) ->\n  {{{run_at(start)} == {to} : S.Value}}:\n"
                    f"  %Equal.sym(G.Expr,{start},{show(tree)},{{==}}) : {{{run_at('_')} == {to} : S.Value}}\n"
                    f"  %Equal.sym(S.Value,{begun},{text},{name}_apart({args})) : {{_ == {to} : S.Value}}\n  {{==}}")
            laws = "\n\n".join([*helpers, *run.definitions, apart, program, join])
            return [run.shared.compact(laws) if run.shared else laws]
        return [*helpers, *run.definitions, run.shared.compact(apart) if compact else apart,
                f"def {name}({run.formal()}) ->\n  {{{begun} == {to} : S.Value}}:\n"
                f"  %Equal.sym(S.Value,{begun},{text},{name}_apart({', '.join(params)})) : {{_ == {to} : S.Value}}\n"
                f"  {{==}}"]
    return [*run.definitions, f"def {name}({run.formal()}) ->\n  {{{begun} == {to} : S.Value}}:\n  {proof}"]
