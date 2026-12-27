"""Propose a proof of a procedure whose callees are given by their results.

A caller is easy to run. Its callees are not: they contain loops over the
digits of a number. So both runs of the caller, the captured body and the
compiled code, see a variable in place of a callee. They then stop at the
call, and an equation from the callee's own proof supplies the result. Both
runs get the same term for it, so they agree at the end.

Nothing here is trusted. A wrong result only makes a lemma fail.
"""

import re
from contextlib import contextmanager
from itertools import count, product

from proof_stages import RUN, STARTING, Stages, called
from proof_terms import FUNCTION, Term, Unsupported, variables, wrap

APPEND = "Semantics_3a_append"
CHOOSE = "Semantics_3a_choose"
EXECUTE = "Goose_3a_execute"
LENDS = {".Wasm_3a_" + x for x in ("LendEvents", "LendSaved", "LendBytes", "LendConstant", "LendChoice")}
ROWS, BYTES = "List<&2,List<&2,Nat>>", "List<&2,Nat>"
JOINED = "Semantics_3a_joined"
LOGGED, UNSIGNED, DIGITS, ENCODED = "N.logged", "Parts.unsigned", "Constant.digits", "Leb.encode"
# The byte in front of the operand of a recorded access.
ACCESSES = {"cg_get": 32, "cg_set": 33}
EVENTS = {*ACCESSES, "cg_record"}
# The same behind a new local. See SaveCall.bend.
SAVES = {"cg_save": 33, "cg_tee": 34}


IMPORTS = """import ./Emission.bend as N
import ./Parts.bend as Parts
import ./ConstantCall.bend as Constant
import ./Immediate.bend as IM
"""
MACHINES = """import ./AccessCall.bend as Get
import ./EventMachine.bend as EM
import ./Fields.bend as FM
import ./LebCall.bend as Call
import ./LebMachine.bend as LM
import ./SignedAddressMachine.bend as AM
"""
SAVING = "import ./SaveCall.bend as Save\n"
POPPED = "import ./Popped.bend as Popped\n"
EXTEND, DROP, FRONT = "Semantics_3a_extend__cells", "Semantics_3a_drop__row", "Semantics_3a_front"
ALONE = """import ./CallMachine.bend as CM
import ./PlainCall.bend as PC
import ./Leb.bend as Leb
import ./LebAlone.bend as Alone
"""


def good(value):
    return Term(".Semantics_3a_Good", (value,))


def number(n):
    return Term("#", (n,))


def listed(items, end=Term(".Nil")):
    for x in reversed(items):
        end = Term(".Con", (x, end))
    return end


def replaced(term, before, after):
    return exchanged(term, {before: after})


def exchanged(term, names):
    """The term with others in place of some subterms. A shared part is rewritten once."""
    done = dict(names)

    def visit(t):
        found = done.get(t)
        if found is None:
            if t.name == "#" or not t.args:
                return t
            args = tuple(map(visit, t.args))
            found = done[t] = t if all(x is y for x, y in zip(args, t.args)) else Term(t.name, args)
        return found

    return visit(term)


def written(terms):
    """Names for the largest tables and buffers that are more than a variable."""
    found, seen = [], set()

    def visit(term):
        if term in seen:
            return
        seen.add(term)
        if term.name in (LOGGED, "Semantics_3a_concat", "Semantics_3a_joined"):
            found.append(term)
        elif term.name != "#":
            for x in term.args:
                visit(x)

    for term in terms:
        visit(term)
    rest = {part: Term("$_") for part in found}
    taken = set().union(*(variables(exchanged(x, rest)) for x in terms)) if found else set()
    free = (n for n in count() if not {f"$rows{n}", f"$code{n}"} & taken)
    return {part: Term(f"${'rows' if part.name == LOGGED else 'code'}{next(free)}") for part in found}


def typed(types, names, terms):
    """The variables that some terms need, with the names of written parts."""
    used = set().union(*map(variables, terms))
    kept = {n: t for n, t in types.items() if "$" + n in used}
    return kept | {name.name[1:]: ROWS if name.name.startswith("$rows") else BYTES for name in names.values()}


def subterms(term, seen=None):
    """Every distinct subterm, the outer ones first."""
    seen = set() if seen is None else seen
    if term in seen:
        return
    seen.add(term)
    yield term
    if term.name != "#":
        for x in term.args:
            yield from subterms(x, seen)


def bound(environment, slot):
    """The value of a name in a captured environment."""
    while environment.name == ".Goose_3a_Bind":
        key, value, environment = environment.args
        if key == number(slot):
            return value.args[0] if value.name == ".Semantics_3a_Good" else None
    return None


def member(record, ordinal):
    while record is not None and record.name == ".Semantics_3a_Field":
        key, value, record = record.args
        if key == number(ordinal):
            return value
    return None


def beneath(locals_):
    """What stands below the arguments of a call: the values that it shares with its caller."""
    while locals_.name == ".Wasm_3a_SetAt":
        locals_ = locals_.args[2]
    return locals_


def local(locals_, slot):
    while locals_.name == ".Wasm_3a_SetAt":
        key, value, locals_ = locals_.args
        if key == number(slot):
            return value
    return None


def cell(fields, offset):
    while fields.name == ".Wasm_3a_Cell":
        key, value, fields = fields.args
        if key == number(offset):
            return value
    return None


def access(events, enabled, code, params, tag, slot):
    """The result of an access to a local: a row unless it is a parameter, and two groups of bytes."""
    rows = Term(LOGGED, (events, enabled, params, code, number(tag), slot))
    return good(Term(".Semantics_3a_Pair", (
        Term(".Semantics_3a_Table", (rows,)),
        Term(".Semantics_3a_Buffer", (code, listed([number(tag)], Term(UNSIGNED, (slot,))))))))


def saved(events, enabled, code, rows, params, kind, tag):
    """The result of a new local that is stored at once: its number, its row, an event and an instruction."""
    slot = Term("Semantics_3a_sum", (number(64), params, Term("Semantics_3a_rows", (rows,))))
    scalar = lambda x: Term(".Semantics_3a_Scalar", (x,))
    extended = lambda table, *cells: Term("Semantics_3a_extend__cells", (table, listed([scalar(x) for x in cells])))
    low = lambda width, x: Term("Bits_3a_low", (number(width), x))
    logged = extended(events, low(32, Term("Semantics_3a_count", (code,))), low(32, slot), number(tag))
    if enabled.name in (".True", ".False"):
        logged = logged if enabled.name == ".True" else events
    else:
        logged = Term("Bool.pick", (Term("$List<&2,List<&2,Nat>>"), enabled, logged, events))
    pair, table = (lambda a, b: Term(".Semantics_3a_Pair", (a, b))), lambda x: Term(".Semantics_3a_Table", (x,))
    return good(pair(pair(Term(".Semantics_3a_Word", (slot,)), table(extended(rows, kind))),
                     pair(table(logged), instruction(code, number(tag), slot).args[0])))


def constant(code, value, wide):
    """The result of an address constant with an unknown value. Its first byte is known."""
    first = Term("Bool.pick", (Term("Nat"), wide, number(66), number(65)))
    return good(Term(".Semantics_3a_Buffer", (code, Term(".Con", (first, Term(DIGITS, (value, wide)))))))


def instruction(code, tag, value):
    """The result of an instruction with one number that is not known."""
    return good(Term(".Semantics_3a_Buffer", (code, Term(".Con", (tag, Term(UNSIGNED, (value,)))))))


def elements(term):
    out = []
    while term.name == ".Con":
        out.append(term.args[0])
        term = term.args[1]
    return out if term.name == ".Nil" else None


def appended(value):
    """The buffer and the bytes that a call added to it."""
    if value.name != ".Semantics_3a_Good" or value.args[0].name != ".Semantics_3a_Buffer":
        return None
    xs, ys = value.args[0].args
    return (xs, ys) if known(ys) else None


def known(term):
    """Whether a list is spelled by its bytes and the digits of unknown numbers."""
    while term.name in (".Con", APPEND):
        term = term.args[term.name == ".Con"]
    return term.name in (".Nil", DIGITS) or term.name.startswith("$digits")


def merged(flag, yes, no):
    """A list with the choice inside its bytes, when both lists have the same shape."""
    if yes == no:
        return yes
    if yes.name != no.name or yes.name not in (".Con", APPEND):
        return None
    at = yes.name == ".Con"
    rest, x, y = merged(flag, yes.args[at], no.args[at]), yes.args[not at], no.args[not at]
    if rest is None:
        return None
    item = x if x == y else Term("Bool.pick", (Term("Nat"), flag, x, y))
    return Term(yes.name, (item, rest) if at else (rest, item))


def separate(value):
    """The value with the last byte of a longer part in a part of its own, and the steps that lead to it."""
    steps = []
    while True:
        long = next((t for t in subterms(value) if t.name == "Semantics_3a_concat" and t.args[1].name == ".Con"
                     and t.args[1].args[1].name == APPEND), None)
        if long is None:
            return value, steps
        xs, (z, (zs, w)) = long.args[0], (long.args[1].args[0], long.args[1].args[1].args)
        after = Term(long.name, (Term(long.name, (xs, Term(".Con", (z, zs)))), listed([w])))
        steps.append((replaced(value, long, Term("$_")), Term("Constant.apart", (xs, z, zs, w))))
        value = replaced(value, long, after)


def literal(term):
    """Whether a list is spelled out, so two of them join without a proof."""
    return (elements(term) is not None) and term.name == ".Con"


def grouped(value):
    """The value with adjacent spelled bytes in one part, and the steps that lead to it."""
    steps, join = [], "Semantics_3a_concat"
    while True:
        two = next((t for t in subterms(value) if t.name == join and literal(t.args[1])
                    and t.args[0].name == join and literal(t.args[0].args[1])), None)
        if two is None:
            return value, steps
        (xs, first), second = two.args[0].args, two.args[1]
        after = Term(join, (xs, listed([*elements(first), *elements(second)])))
        lemma = Term("Parts.assoc", (xs, first, second))
        steps.append(f"Equal.sym(List<&2,Nat>,{two.pretty()},{after.pretty()},{lemma.pretty()})")
        value, motive = replaced(value, two, after), replaced(value, two, Term("$_"))
        steps[-1] = steps[-1], motive


def alike(book, types, left, right, name="alike"):
    """Lemmas for two results that group their bytes differently, or None.

    Every flag that still picks bytes is settled first, since a callee may
    add a byte for one value only.
    """
    found = {t.args[0].args[0].args[0] if t.name == CHOOSE else t.args[1] for x in (left, right) for t in subterms(x)
             if (t.name == CHOOSE and t.args[0].name == ".Semantics_3a_Good" and t.args[0].args[0].name == ".Semantics_3a_Bit")
             or t.name == "Bool.pick"}
    flag = next((n for n, kind in types.items() if kind == "Bool" and Term("$" + n) in found), None)
    binds = ", ".join(f"+{n}: {t}" for n, t in types.items())
    head = f"def {name}({binds}) ->\n  {{{left.pretty()} ==\n   {right.pretty()} : S.Value}}:\n"
    if flag is None:
        (a, before), (b, after) = grouped(left), grouped(right)
        if a != b:
            return None
        proof = [f"%{e} : {{{motive.pretty()} == {right.pretty()} : S.Value}}" for e, motive in before]
        proof += [f"%{e} : {{{a.pretty()} == {motive.pretty()} : S.Value}}" for e, motive in after]
        return [head + "".join(f"  {line}\n" for line in proof) + "  {==}"]
    rest = {n: t for n, t in types.items() if n != flag}
    helpers = []
    for bit in ("True", "False"):
        sides = (book.quote(book.unquote(replaced(x, Term("$" + flag), Term("." + bit)))) for x in (left, right))
        more = alike(book, rest, *sides, f"{name}_{bit.lower()}")
        if more is None:
            return None
        helpers += more
    cases = "\n".join(f"    case {bit}{{}}: {name}_{bit.lower()}({', '.join(rest)})" for bit in ("True", "False"))
    return [*helpers, head + f"  match {flag}:\n{cases}"]


def chosen(flag, yes, no):
    """One result for both values of a flag, with the choice inside the bytes."""
    if yes == no:
        return yes
    (xs, a), (zs, b) = appended(yes) or (None, None), appended(no) or (None, None)
    if xs is None or xs != zs:
        return None

    ys = merged(flag, a, b)
    if ys is None:
        if elements(a) is None or elements(b) is None:
            return None
        ys = Term("Bool.pick", (Term("$List<&2,Nat>"), flag, a, b))
    return good(Term(".Semantics_3a_Buffer", (xs, ys)))


def applies(capture, wasm):
    """Whether a procedure is a run of direct calls that write its record."""
    emission = capture.emission or {}
    if not (emission.get("procedure") and emission.get("calls") and "code" in emission):
        return False
    evidence = capture.evidence
    words = {t["id"]: t["text"] for t in evidence["tokens"]}
    nodes = {n["id"]: n for n in evidence["nodes"]}
    # The runs of other callees need no lemma of their own.
    return any(words[nodes[f["root"]]["token"]] in {*EVENTS, "wa_const"} for f in evidence["functions"] if "known" not in f)


class Callees:
    """The results of a caller's direct callees, on both sides."""

    def __init__(self, book, capture, wasm, target):
        self.book, self.capture = book, capture
        book.opaque.update((LOGGED, UNSIGNED, DIGITS, ENCODED))
        evidence = capture.evidence
        words = {t["id"]: t["text"] for t in evidence["tokens"]}
        nodes = {n["id"]: n for n in evidence["nodes"]}
        # A function with its own proof has no code here, only its answers. No rule for its name applies.
        self.functions = {f["index"]: ("its own proof" if "known" in f else words[nodes[f["root"]]["token"]], len(f["params"]))
                          for f in evidence["functions"]}
        # A callee that lends the record on is no unit. Both runs go through it.
        self.whole = set()
        self.search(book.quote(book.invoke("Capture_3a_tree", ())))
        self.names = {c["function_index"]: "its own proof" if "known" in c else c["name"] for c in wasm["callees"]}
        # The caller's code keeps the names of its callees, apart from the runtime's.
        self.codes = {i: book.quote(book.invoke(f"Target_3a_callee{i}", ())) for i, n in self.names.items()}
        self.spelled = {self.codes[i]: Term(f"Target.callee{i}") for i, n in self.names.items() if not n.startswith("$") and n not in {*self.whole, "its own proof"} - set(SAVES)}
        self.indices = {name: i for i in self.names if (name := self.spelled.get(self.codes[i]))}
        book.opaque.update(name.name for name in self.indices)
        self.helpers, self.count, self.shapes = [], 0, {}
        self.writer = re.search(r"^def (writer\d+)\(", target, re.M)
        self.recorded, self.saving, self.alone, self.popped = False, False, False, False

    def search(self, tree):
        """Whether a tree calls a writer that records events. Note the callees that do."""
        found = False
        if tree.name == "#":
            return found
        if tree.name == ".Goose_3a_Call" and tree.args[0].args[0]:
            name = self.functions[tree.args[0].args[0]][0]
            if name in EVENTS:
                return True
            if found := self.search(tree.args[1]):
                self.whole.add(name)
            return found
        for x in tree.args:
            found = self.search(x) or found
        return found

    def flags(self, term):
        """The open flags that a callee reads itself."""
        names = [f"p{len(self.capture.parameters) - len(self.capture.globals) + i}" for i in range(len(self.capture.globals))]
        return [n for n in names if "$" + n in variables(term)]

    def direct(self, call):
        """The result of a call that runs through for every value of the flags."""
        # The code so far may name a flag too, which is no choice of this callee.
        code = next((t for t in subterms(call) if t.name in ("Semantics_3a_concat", "Semantics_3a_joined")), None)
        held = {} if code is None else {Term("$written"): code}
        for hole, term in held.items():
            call = replaced(call, term, hole)
        for term in {t for t in subterms(call) if t.name == DIGITS}:
            held[Term(f"$digits{len(held)}")] = term
        for hole, term in held.items():
            call = replaced(call, term, hole)
        flags = self.flags(call)

        def value(left, term):
            if left:
                name = Term("$" + left[0])
                yes, no = (value(left[1:], replaced(term, name, Term(x))) for x in (".True", ".False"))
                return yes and no and chosen(name, yes, no)
            result = self.book.quote(self.book.unquote(term))
            return result if appended(result) else None

        result = value(flags, call)
        for hole, term in reversed(held.items()):
            result = result and replaced(result, hole, term)
        return result, flags

    @staticmethod
    def ended(result):
        """Whether a run is over, up to a few open tests."""
        parts = subterms(result)
        return (result.name in (".Semantics_3a_Good", CHOOSE) and sum(t.name == CHOOSE for t in parts) <= 8
                and not any(t.name in (EXECUTE, FUNCTION) or t.name.startswith(("Wasm_3a_", ".Wasm_3a_")) for t in parts))

    def wide(self):
        """The flag for 64-bit addresses."""
        for i, item in enumerate(self.capture.globals):
            if item["name"] == "cg_wide":
                return Term(f"$p{len(self.capture.parameters) - len(self.capture.globals) + i}")
        raise Unsupported("an address constant needs the width of an address")

    def constants(self, index, whole):
        """The compiled constant writer for any value, proved once for each shape of its inputs."""
        locals_, wide = whole.args[1], self.wide()
        value, output = local(locals_, 1).args[0], local(locals_, 0)
        shape = replaced(replaced(locals_, value, Term("$x")), output, Term(output.name, (Term("$ptr"), Term("$xs"), *output.args[2:])))
        name = self.shapes.setdefault((index, shape), f"constant{len(self.shapes)}")
        flags = sorted(v[1:] for v in variables(shape) if v not in ("$x", "$ptr", "$xs"))
        args = ", ".join(["xs", "x", "ptr", "m", *flags])
        if not any(h.startswith(f"def {name}(") for h in self.helpers):
            binds = "+xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat" + "".join(f", +{f}: Bool" for f in flags)
            code, state, flag = f"Target.callee{index}()", shape.pretty(), wide.pretty()
            self.helpers += [
                f"def {name}_ran({binds}) ->\n  {{W.constant_result({code},{state},m) == AM.paths(xs,x,{flag}) : S.Value}}:\n"
                f"  match {flag}:\n    case True{{}}: {{==}}\n    case False{{}}: {{==}}",
                f"def {name}_space() -> {{W.reservation({code}) == 56n : Nat}}:\n  {{==}}",
                f"def {name}({binds}) ->\n  {{W.signed_const({code},{state},m) == S.Good{{S.Buffer{{xs,Constant.bytes(x,{flag})}}}} : S.Value}}:\n"
                f"  Constant.compiled({code},{state},m,AM.paths(xs,x,{flag}),S.Good{{S.Buffer{{xs,Constant.bytes(x,{flag})}}}},"
                f"{name}_space(),{name}_ran({args}),Constant.paths(xs,x,{flag}))"]
        given = Term(name, (output.args[1], value, output.args[0], Term("$m"), *(Term("$" + f) for f in flags)))
        return constant(output.args[1], value, wide), given.pretty()

    def digits(self, index, whole):
        """The compiled number writer for any value. The caller masks it."""
        value, output = local(whole.args[1], 1).args[0], local(whole.args[1], 0)
        if value.name != "Bits_3a_low" or value.args[0] != number(64):
            raise Unsupported("a number is not masked for its writer")
        base = beneath(whole.args[1])
        if base.name != ".Wasm_3a_BaseLocals":
            if not any(h.startswith("def digits_in(") for h in self.helpers):
                if not self.writer:
                    raise Unsupported("a number needs the code of its writer")
                self.alone = True
                self.helpers.append(
                    f"def digits_in(+base: W.Locals, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->\n"
                    f"  {{W.run(Target.callee{index}(),LM.arguments_in(base,ptr,xs,B.low(64n,x)),m) == S.Good{{S.Buffer{{xs,Leb.encode(10n,B.low(64n,x))}}}} : S.Value}}:\n"
                    f"  Alone.called_in(base,Target.callee{index}(),{{==}},xs,x,ptr,m)")
            result = good(Term(".Semantics_3a_Buffer", (output.args[1], Term(ENCODED, (number(10), value)))))
            return result, Term("digits_in", (base, output.args[1], value.args[1], output.args[0], Term("$m"))).pretty()
        if not any(h.startswith("def digits(") for h in self.helpers):
            if not self.writer:
                raise Unsupported("a number needs the code of its writer")
            self.alone = True
            self.helpers += [
                f"def digits_code() -> {{Target.callee{index}() == Target.{self.writer[1]}() : W.Code}}:\n  {{==}}",
                f"def digits(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->\n"
                f"  {{W.run(Target.callee{index}(),LM.arguments_in(W.BaseLocals{{}},ptr,xs,B.low(64n,x)),m) == S.Good{{S.Buffer{{xs,Leb.encode(10n,B.low(64n,x))}}}} : S.Value}}:\n"
                f"  Alone.called(Target.callee{index}(),digits_code(),xs,x,ptr,m)"]
        # Bend runs the writer to compare another name for its digits.
        result = good(Term(".Semantics_3a_Buffer", (output.args[1], Term(ENCODED, (number(10), value)))))
        return result, Term("digits", (output.args[1], value.args[1], output.args[0], Term("$m"))).pretty()

    def lemma(self, types, statement, flags, proof="{==}"):
        name = f"fact{self.count}"
        self.count += 1
        binds = ", ".join(f"+{n}: {t}" for n, t in types.items())
        if flags:
            cases = "\n".join(f"    case {' '.join(x + '{}' for x in case)}: {proof}" for case in product(("True", "False"), repeat=len(flags)))
            proof = f"match {' '.join(flags)}:\n{cases}"
        self.helpers.append(f"def {name}({binds}) ->\n  {statement}:\n  {proof}")
        return f"{name}({', '.join(types)})"

    def machine(self, body, call, whole, types):
        """The result of a compiled call, and a proof of it. The call has a variable for its code."""
        index = self.indices.get(body)
        if index is None:
            return None
        name, hole = self.names[index], Term("$callee")
        if name in ACCESSES:
            state = next((x for x in call.args if x.name == ".Wasm_3a_SetAt"), None)
            slot, record = local(state, 1), local(state, 0)
            pointer, _, fields = record.args
            (header0, rows), (header2, packed) = cell(fields, 0).args, cell(fields, 5).args
            data0, _, _, events = rows.args
            data2, _, code = packed.args
            enabled, params = cell(fields, 4).args[0], cell(fields, 115).args[0]
            tag, slot = ACCESSES[name], slot.args[0]
            result = access(events, enabled, code, params, tag, slot)
            self.accesses(index, tag)
            # The lemma, the call and its result are spelled alike. The kernel
            # then compares them without a look at the callee.
            given = (events, enabled, code, params, slot, pointer, data0, header0, data2, header2, Term("$m"))
            lent = Term("Get.input", (events, enabled, code, params, slot, pointer, data0, header0, data2, header2))
            whole = replaced(whole, whole.args[1], lent)
            told = Term("N.accessed", (events, enabled, params, code, number(tag), slot))
            return result, told, whole, Term(f"access{index}", given).pretty()
        elif name in SAVES:
            state = whole.args[1]
            kind, record = local(state, 1).args[0], local(state, 0)
            pointer, _, fields = record.args
            tables = []
            for offset in (0, 5, 9):
                header, rows = cell(fields, offset).args
                tables.append((header, rows.args[0], rows.args[2 if offset == 5 else 3]))
            (header0, data0, events), (header2, data2, code), (header3, data3, rows) = tables
            enabled, params = cell(fields, 4).args[0], cell(fields, 115).args[0]
            self.saves(index, SAVES[name])
            places = (pointer, data0, header0, data2, header2, data3, header3)
            given = (events, enabled, code, rows, params, kind)
            whole = replaced(whole, state, Term("Save.input", (*given, *places)))
            told = Term("Save.saved", (*given, number(SAVES[name])))
            return saved(*given, SAVES[name]), told, whole, Term(f"save{index}", (*given, *places, Term("$m"))).pretty()
        elif name == "wb_u" and variables(local(whole.args[1], 1)):
            # The writer's loop does not end for a number that is not known.
            result, proof = self.digits(index, whole)
            value, output = local(whole.args[1], 1).args[0], local(whole.args[1], 0)
            lent = Term("LM.arguments_in", (beneath(whole.args[1]), output.args[0], output.args[1], value))
            return result, result, replaced(whole, whole.args[1], lent), proof
        else:
            result, flags = self.direct(replaced(call, hole, self.codes[index]))
            proof = "{==}"
            if result is None and name == "wa_const":
                result, proof = self.constants(index, whole)
                return result, result, whole, proof
            if result is None:
                # The callee writes no bytes, or its result still has open tests in it.
                result, flags = self.book.quote(self.book.unquote(replaced(call, hole, self.codes[index]))), ()
                if not self.ended(result):
                    return None
        here = replaced(whole, hole, body)
        return result, result, whole, self.lemma(types, f"{{{here.pretty()} ==\n   {result.pretty()} : S.Value}}", flags, proof)

    def saves(self, index, tag):
        """The compiled allocation of a local is proved once, like an access."""
        name, code = f"save{index}", f"Target.callee{index}()"
        if any(h.startswith(f"def {name}_in(") for h in self.helpers):
            return
        if not self.writer:
            raise Unsupported("a new local needs the writer of its number")
        self.recorded = self.saving = True
        state = ("+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +params: Nat, +kind: Nat, "
                 "+r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat")
        given = "events,on,code,rows,params,kind,r,d,h,b,k,p,q,m"
        fields, slot = "Save.input(events,on,code,rows,params,kind,r,d,h,b,k,p,q)", "Save.number(params,rows)"
        self.helpers += [
            f"def {name}_more() -> Nat:\n  Nat.sub(LM.allowance({code}),9n)",
            f"""def {name}_in(+fuel: Nat, {state}) ->
  {{W.emit_with({code},{fields},m,11n,fuel) ==
   Save.machine(Save.added(rows,kind,{slot}),events,on,code,{tag}n,{slot},FM.Procedure{{Call.code(),9n+{name}_more(),W.BaseLocals{{}}}},fuel,k,m) : S.Value}}:
  {{==}}""",
            f"""def {name}({state}) ->
  {{W.emit({code},{fields},m,11n) == Save.saved(events,on,code,rows,params,kind,{tag}n) : S.Value}}:
  Save.called({name}_more(),{code},{tag}n,{given},{name}_in(10n,{given}))"""]

    def accesses(self, index, tag):
        """The compiled access is proved once. Its operand goes through the general writer of numbers."""
        name, code = f"access{index}", f"Target.callee{index}()"
        if any(h.startswith(f"def {name}_in(") for h in self.helpers):
            return
        if not self.writer:
            raise Unsupported("an access needs the writer of its operand")
        self.recorded = True
        state = ("+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +r: Nat, "
                 "+d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat")
        given, inner = "events,on,code,params,slot,r,d,h,b,k,m", f"events,on,code,params,slot,{tag}n"
        fields = "Get.input(events,on,code,params,slot,r,d,h,b,k)"
        writer = f"FM.Procedure{{Call.code(),9n+{name}_more(),W.BaseLocals{{}}}}"
        self.helpers += [
            f"def {name}_more() -> Nat:\n  Nat.sub(LM.allowance({code}),9n)",
            f"""def {name}_in(+fuel: Nat, {state}) ->
  {{W.emit_with({code},{fields},m,11n,fuel) ==
   EM.paths_in({inner},{writer},fuel,k,m) : S.Value}}:
  {{==}}""",
            f"""def {name}({state}) ->
  {{W.emit({code},{fields},m,11n) == N.accessed(events,on,params,code,{tag}n,slot) : S.Value}}:
  Get.accessed({name}_more(),{code},{tag}n,{given},{name}_in(10n,{given}))"""]


class Lending(Stages):
    """The turns of a compiled run, with a callee's result in place of its run."""

    def __init__(self, book, types, callees):
        super().__init__(book, types)
        self.callees, self.general = callees, {}

    def shorten(self, code):
        """The code with a name for the body of each callee."""
        if code in self.callees.spelled:
            return self.callees.spelled[code]
        if code.name == "#" or not code.args:
            return code
        return Term(code.name, tuple(map(self.shorten, code.args)))

    # More of them make the kernel repeat work.
    stride = 24

    def turn(self, walk, frame, stride=1):
        """Some turns. The stack check of a nested caller looks into the callees behind the names."""
        value = super().turn(walk, frame, stride)
        if value.name != RUN or value.args[2].name != "Bool.pick":
            return value
        _, fits, then, _ = value.args[2].args
        if then.args[0].name != STARTING:
            return value
        fits = exchanged(fits, {name: code for code, name in self.callees.spelled.items()})
        if self.book.quote(self.book.unquote(fits)) != Term(".True"):
            return value
        return Term(RUN, (*value.args[:2], then, *value.args[3:]))

    def ahead(self, value):
        """The runs that a value still waits for. A callee that did not run through is proved by itself."""
        runs = super().ahead(value)
        if any(t.name == RUN for run in runs for t in subterms(run.args[2].args[0])):
            raise Unsupported("the run waits for a test in a callee: " + value.pretty()[:300])
        return runs

    def result(self, walk, frame):
        """The value after a call, and the parts of the lemma for that turn."""
        state, code, plan, rest = walk.args
        if state.name != ".Wasm_3a_Resting" or plan.name not in LENDS or code.name != ".Wasm_3a_Call":
            return None
        index, arity, body, tail = code.args
        hole, after = Term("$callee"), Term("$c0")
        kept = {tail: after} if tail.args else {}
        for piece in self.pieces(Term(walk.name, (state, tail, plan, rest))):
            kept.setdefault(piece, Term(f"$c{len(kept)}"))
        routes = self.routes(rest, lambda c: kept.get(c, c))
        opened = Term(walk.name, (state, Term(code.name, (index, arity, hole, kept.get(tail, tail))), plan, routes))
        value = self.turn(opened, frame)
        if value.name != RUN or value.args[2].name != "Bool.pick":
            return None
        _, fits, then, other = value.args[2].args
        landing = then.args[0].args[0]
        call = landing.args[0]
        if hole not in subterms(call) or hole in subterms(replaced(then, call, Term("$_"))):
            return None
        whole = self.folded(plan, call)
        found = self.callees.machine(body, call, whole, self.types)
        if found is None:
            return None
        result, told, whole, fact = found
        end = self.book.quote(self.book.unquote(replaced(value, value.args[2], replaced(then, call, result))))
        return opened, value, fits, then, other, call, told, fact, end, kept, body, whole

    def folded(self, plan, call):
        """The call of a callee's runner as the interpreter spells it, before any of its steps."""
        locals_ = next(x for x in (*call.args, *subterms(call)) if x.name in (".Wasm_3a_SetAt", ".Wasm_3a_FlagAt", ".Wasm_3a_BaseLocals"))
        head, room = {"LendEvents": ("emit", (plan.args[1],)), "LendSaved": ("emit", (plan.args[1],)), "LendBytes": ("run", ()),
                      "LendConstant": ("signed__const", ()), "LendChoice": ("field__const", ())}[plan.name[9:]]
        whole = Term("Wasm_3a_" + head, (Term("$callee"), locals_, Term("$m"), *room))
        if self.book.quote(self.book.invoke(whole.name, tuple(map(self.book.unquote, whole.args)))) != call:
            raise Unsupported("a call is not spelled by its runner")
        return whole

    def known(self, name, *args):
        return self.book.quote(self.book.invoke(name, tuple(map(self.book.unquote, args))))

    def popped(self, fuel, walk, frame):
        """The run of a callee that removes the row which a table has just got. It takes the table apart."""
        dropped = {t.args[0] for t in subterms(walk.args[2]) if t.name == ".Wasm_3a_Dropping"}
        tables = [t for at in dropped if (value := cell(frame[2], at.args[0])) for t in subterms(value) if t.name == EXTEND][:1]
        if not tables:
            return None
        table, (xs, cells) = tables[0], tables[0].args
        head, rest, hole = Term("$popped_head"), Term("$popped_rest"), Term("$ys")
        apart = lambda x: self.book.quote(self.book.unquote(replaced(x, table, Term(".Con", (head, rest)))))
        with self.under({**self.types, "popped_head": BYTES, "popped_rest": ROWS}):
            ran, result = self.prove(fuel, apart(walk), tuple(map(apart, frame)))
        end = replaced(result, Term(FRONT, (rest, head)), hole)
        if {head.name, rest.name} & variables(end):
            raise Unsupported("a removed row is still in use")
        self.callees.popped = True
        given = f"{xs.pretty()},{cells.pretty()}"
        for name in ("head", "rest"):
            ran = re.sub(rf"\bpopped_{name}\b", f"Popped.{name}({given})", ran)
        run = replaced(self.run(number(fuel), self.spell(walk), frame), table, hole)
        return (f"Popped.closed(+ys => {run.pretty()},\n    +ys => {end.pretty()},\n    {given},{ran})",
                self.book.quote(self.book.unquote(replaced(end, hole, xs))))

    def nested(self, fuel, walk, frame):
        """The run of a callee that lends the record on, and the run behind it for each of its ends."""
        state, code, after, rest = walk.args
        lend, fn, inputs, stack, locals_, top, room = state.args
        want, keys, free, spare, plan, _ = lend.args
        depth, record, fields, _, m, limit = frame
        at, self.count = self.count, self.count + 1
        inner = (number(depth.args[0] - 1), record, self.known("Wasm_3a_borrowed__fields", fields, want, free), keys, m,
                 self.known("Nat.sub", limit, top))
        size = self.known("Nat.add", self.known("Wasm_3a_code__size", fn), self.known("Wasm_3a_plan__size", plan))
        begin = Term(walk.name, (Term(".Wasm_3a_Resting", (Term(".Wasm_3a_EmptyStack"), inputs, number(0), spare)), fn, plan, Term(".Nil")))
        ran, result = self.popped(size.args[0], begin, inner) or self.prove(size.args[0], begin, inner)
        kept = {}
        for piece in self.pieces(walk):
            kept.setdefault(piece, Term(f"$c{len(kept)}"))
        one, left = Term(".Succ", (Term("$fuel"),)), number(fuel - 1)

        def behind(result, named):
            back = Term(".Wasm_3a_Back", (Term("Wasm_3a_land__whole", (result, fields, want, free, stack)), locals_, top, room))
            return Term(walk.name, (back, named(code), after, self.routes(rest, named)))

        def ahead(result, count, named):
            return self.run(count, behind(result, named), frame)

        def landed(result):
            """The run behind the callee, from one of its results."""
            place, self.count = self.count, self.count + 1
            here = ahead(result, left, self.named)
            if result.name == CHOOSE and test_of(result) is not None:
                test, yes, no = result.args
                (first, a), (second, b) = landed(yes), landed(no)
                end = Term(CHOOSE, (test, a, b))
                split = Term(CHOOSE, (good(Term(".Semantics_3a_Bit", (Term("$test"),))), yes, no))
                parts = Term(CHOOSE, (split.args[0], ahead(yes, Term("$fuel"), abstracted), ahead(no, Term("$fuel"), abstracted)))
                middle = Term(CHOOSE, (test, ahead(yes, left, self.named), ahead(no, left, self.named)))
                self.helpers.append(
                    f"def fork{place}({self.binders}{codes}, +fuel: Nat, +test: Bool) ->\n  {{{ahead(split, Term('$fuel'), abstracted).pretty()} ==\n"
                    f"   {parts.pretty()} : S.Value}}:\n  match test:\n    case True{{}}: {{==}}\n    case False{{}}: {{==}}")
                step = f"fork{place}({given}, {left.pretty()}, {test_of(result).pretty()})"
                proof = (f"P.both({','.join(x.pretty() for x in (test, middle.args[1], a, middle.args[2], b))},{first},{second})")
            else:
                back = Term(".Wasm_3a_Back", (self.known("Wasm_3a_land__whole", result, fields, want, free, stack), locals_, top, room))
                following = Term(walk.name, (back, code, after, rest))
                proof, end = self.prove(fuel - 1, following, frame)
                middle = self.run(left, self.spell(following), frame)
                hidden = Term(walk.name, (back, abstracted(code), after, self.routes(rest, abstracted)))
                self.helpers.append(
                    f"def land{place}({self.binders}{codes}, +fuel: Nat) ->\n  {{{ahead(result, Term('$fuel'), abstracted).pretty()} ==\n"
                    f"   {self.run(Term('$fuel'), hidden, frame).pretty()} : S.Value}}:\n  {{==}}")
                step = f"land{place}({given}, {left.pretty()})"
            self.helpers.append(
                f"def from{place}({self.binders}) ->\n  {{{here.pretty()} ==\n   {end.pretty()} : S.Value}}:\n"
                f"  Equal.trans(S.Value,{here.pretty()},\n    {middle.pretty()},\n    {end.pretty()},\n    {step},\n    {proof})")
            return f"from{place}({self.args})", end

        def abstracted(code):
            return kept.get(code, code)

        codes = "".join(f", +{name.name[1:]}: W.Code" for name in kept.values())
        given = ", ".join([*self.types, *(self.named(c).pretty() for c in kept)])
        rest_proof, answer = landed(result)
        # The callee's run has its own fuel, which follows from its code.
        inside = Term(walk.name, (begin.args[0], abstracted(fn), plan, Term(".Nil")))
        shown = Term(walk.name, (Term(STARTING, (lend, abstracted(fn), *state.args[2:])), abstracted(code), after, self.routes(rest, abstracted)))
        start = self.run(one, shown, frame).pretty()
        result_run = self.run(Term("$size"), inside, inner)
        length = plan.pretty()

        def measure(code):
            return f"Nat.add(W.code_size({code.pretty()}),W.plan_size({length}))"

        self.helpers += [
            f"def start{at}({self.binders}{codes}, +fuel: Nat, +size: Nat, +result: S.Value,\n"
            f"    sized: {{{measure(abstracted(fn))} == size : Nat}},\n    ran: {{{result_run.pretty()} == result : S.Value}}) ->\n"
            f"  {{{start} ==\n   {ahead(Term('$result'), Term('$fuel'), abstracted).pretty()} : S.Value}}:\n"
            f"  %ran : {{{start} ==\n   {ahead(Term('$_'), Term('$fuel'), abstracted).pretty()} : S.Value}}\n"
            f"  %sized : {{{start} ==\n   {ahead(self.run(Term('$_'), inside, inner), Term('$fuel'), abstracted).pretty()} : S.Value}}\n  {{==}}",
            f"def size{at}() -> {{{measure(self.named(fn))} == {size.pretty()} : Nat}}:\n  {{==}}"]
        here = self.run(Term(".Succ", (left,)), self.spell(walk), frame)
        middle = ahead(result, left, self.named)
        step = f"start{at}({given}, {left.pretty()}, {size.pretty()}, {result.pretty()}, size{at}(), {ran})"
        self.helpers.append(
            f"def from{at}({self.binders}) ->\n  {{{here.pretty()} ==\n   {answer.pretty()} : S.Value}}:\n"
            f"  Equal.trans(S.Value,{here.pretty()},\n    {middle.pretty()},\n    {answer.pretty()},\n    {step},\n    {rest_proof})")
        return f"from{at}({self.args})", answer

    @contextmanager
    def under(self, types):
        """Lemmas with other variables in front."""
        kept = self.types, self.binders, self.args
        self.types, self.binders, self.args = types, ", ".join(f"+{n}: {t}" for n, t in types.items()), ", ".join(types)
        try:
            yield
        finally:
            self.types, self.binders, self.args = kept

    def prove(self, fuel, walk, frame):
        """The run from here. After a call it no longer matters how the code so far came about."""
        names = written((*walk.args[0].args, *frame)) if walk.args[0].name == ".Wasm_3a_Resting" else {}
        if not names:
            return self.proceed(fuel, walk, frame)
        plain, inner = exchanged(walk, names), tuple(exchanged(x, names) for x in frame)
        key = fuel, plain, inner
        if key not in self.general:
            types = typed(self.types, names, (*plain.args, *inner))
            with self.under(types):
                self.general[key] = types, *self.proceed(fuel, plain, inner)
        types, proof, result = self.general[key]
        given = {n: n for n in types} | {name.name[1:]: part.pretty() for part, name in names.items()}
        result = exchanged(result, {name: part for part, name in names.items()})
        return f"{proof.split('(')[0]}({', '.join(given.values())})", result

    def forked(self, fuel, walk, result, frame):
        """The run behind a call whose result has open tests in front."""
        place, self.count = self.count, self.count + 1
        test, sides, proofs = result.args[0], [], []
        for x in result.args[1:]:
            sides.append(self.book.quote(self.book.unquote(replaced(walk, result, x))))
            proofs.append(self.prove(fuel, sides[-1], frame))
        kept = {}
        for piece in self.pieces(walk):
            kept.setdefault(piece, Term(f"$c{len(kept)}"))

        def abstracted(code):
            return kept.get(code, code)

        def told(walk):
            state, code, plan, rest = walk.args
            return self.run(Term("$fuel"), Term(walk.name, (called(state, abstracted), abstracted(code), plan, self.routes(rest, abstracted))), frame)

        choice = good(Term(".Semantics_3a_Bit", (Term("$test"),)))
        codes = "".join(f", +{name.name[1:]}: W.Code" for name in kept.values())
        opened = replaced(walk, result, Term(CHOOSE, (choice, *result.args[1:])))
        self.helpers.append(
            f"def fork{place}({self.binders}{codes}, +fuel: Nat, +test: Bool) ->\n  {{{told(opened).pretty()} ==\n"
            f"   {Term(CHOOSE, (choice, *map(told, sides))).pretty()} : S.Value}}:\n  match test:\n    case True{{}}: {{==}}\n    case False{{}}: {{==}}")
        left = number(fuel)
        here, (yes, no) = self.run(left, self.spell(walk), frame), (self.run(left, self.spell(side), frame) for side in sides)
        (first, a), (second, b) = proofs
        middle, end = Term(CHOOSE, (test, yes, no)), Term(CHOOSE, (test, a, b))
        given = ", ".join([*self.types, *(self.named(c).pretty() for c in kept)])
        self.helpers.append(
            f"def from{place}({self.binders}) ->\n  {{{here.pretty()} ==\n   {end.pretty()} : S.Value}}:\n"
            f"  Equal.trans(S.Value,{here.pretty()},\n    {middle.pretty()},\n    {end.pretty()},\n"
            f"    fork{place}({given}, {left.pretty()}, {test_of(result).pretty()}),\n"
            f"    P.both({','.join(x.pretty() for x in (test, yes, a, no, b))},{first},{second}))")
        return f"from{place}({self.args})", end

    def proceed(self, fuel, walk, frame):
        if walk.args[0].name == ".Wasm_3a_Back" and walk.args[0].args[0].args:
            result = walk.args[0].args[0].args[0]
            if result.name == CHOOSE and test_of(result) is not None:
                return self.forked(fuel, walk, result, frame)
        if walk.args[0].name == STARTING and walk.args[0].args[0].args[4].name != ".Wasm_3a_Arrived":
            return self.nested(fuel, walk, frame)
        lent = self.result(walk, frame)
        if lent is None:
            return super().prove(fuel, walk, frame)
        opened, value, fits, then, other, call, result, fact, end, kept, body, whole = lent
        at, self.count = self.count, self.count + 1
        real = {name: code for code, name in kept.items()}
        after = end.args[2]
        for name, code in real.items():
            after = replaced(after, name, code)
        proof, answer = self.prove(fuel - 1, after, frame)
        hole, one = Term("$callee"), Term(".Succ", (Term("$fuel"),))
        code = opened.args[1]
        closed = Term(opened.name, (opened.args[0], Term("$whole"), *opened.args[2:]))
        names = [hole, *real]
        binds = "".join(f", +{n.name[1:]}: W.Code" for n in names)
        start = self.run(one, closed, frame).pretty()

        def turned(walk):
            parts = (*value.args[:2], walk, *value.args[3:])
            return f"{{{Term(RUN, parts).pretty()} ==\n   {end.pretty()} : S.Value}}"

        picked = Term("Bool.pick", (value.args[2].args[0], Term("$_"), replaced(then, call, whole), other))
        self.helpers.append(
            f"def turn{at}({self.binders}{binds}, +whole: W.Code, +fuel: Nat, same: {{{code.pretty()} == whole : W.Code}},\n"
            f"    fits: {{True{{}} == {fits.pretty()} : Bool}}, ran: {{{result.pretty()} == {whole.pretty()} : S.Value}}) ->\n"
            f"  {{{start} ==\n   {end.pretty()} : S.Value}}:\n"
            f"  %same : {{{self.run(one, Term(closed.name, (closed.args[0], Term('$_'), *closed.args[2:])), frame).pretty()} ==\n"
            f"   {end.pretty()} : S.Value}}\n"
            f"  %fits : {turned(picked)}\n"
            f"  %ran : {turned(replaced(then, call, Term('$_')))}\n  {{==}}")
        spelled = body
        self.helpers.append(f"def fits{at}() -> {{True{{}} == {replaced(fits, hole, spelled).pretty()} : Bool}}:\n  {{==}}")
        exposed = Term(code.name, (*code.args[:2], spelled, self.named(real.get(code.args[3], code.args[3]))))
        opening = self.unfolding(walk.args[1], exposed) if self.named(walk.args[1]) else None
        left = Term("#", (fuel - 1,))
        here = self.run(Term(".Succ", (left,)), self.spell(walk), frame)
        middle = self.run(left, self.spell(after), frame)
        given = [*self.types, spelled.pretty(), *(self.named(c).pretty() for c in real.values()),
                 self.named(walk.args[1]).pretty(), left.pretty()]
        called = replaced(whole, hole, spelled)
        step = (f"turn{at}({', '.join(given)}, {opening}(), fits{at}(),\n"
                f"      Equal.sym(S.Value,{called.pretty()},{result.pretty()},{fact}))")
        self.helpers.append(
            f"def from{at}({self.binders}) ->\n  {{{here.pretty()} ==\n   {answer.pretty()} : S.Value}}:\n"
            f"  Equal.trans(S.Value,{here.pretty()},\n    {middle.pretty()},\n    {answer.pretty()},\n    {step},\n    {proof})")
        return f"from{at}({self.args})", answer


class Split(Unsupported):
    """The calls after a test depend on its outcome."""

    def __init__(self, name):
        super().__init__(f"the calls after a test of {name} depend on its outcome")
        self.name = name


class Body:
    """The captured body of a caller, with a variable for every callee that has a known result."""

    def __init__(self, book, callees, names, conditions=None, checked=False):
        self.book, self.callees = book, callees
        self.conditions, self.checked = conditions, checked
        self.functions = callees.functions
        self.names = names
        self.bodies, self.shared = {}, {}

    def shape(self, tree):
        """The tree with the bodies of known callees taken out."""
        if tree.name == "#" or not tree.args:
            return tree
        if tree.name == ".Goose_3a_Call":
            index = tree.args[0].args[0]
            if index and self.functions[index][0] in set(ACCESSES) | self.known:
                return Term(tree.name, (tree.args[0], self.taken(index, tree.args[1], self.functions[index][1])))
        return Term(tree.name, tuple(map(self.shape, tree.args)))

    def taken(self, index, body, count):
        if count:
            if body.name != ".Goose_3a_Let":
                raise Unsupported("expected the arguments of a call")
            slot, value, rest = body.args
            return Term(body.name, (slot, self.shape(value), self.taken(index, rest, count - 1)))
        self.bodies[index] = body
        return Term(f"$b{index}")

    def prepared(self, tree, environment):
        """The captured tree after its loops are unrolled, and the same for each callee."""
        self.known = {*self.callees.names.values(), "wb_op"} - self.callees.whole
        shape = self.shape(tree)
        self.real = {}
        for index, body in list(self.bodies.items()):
            ready = self.book.quote(self.book.invoke("Goose_3a_prepare", (self.book.unquote(body), environment)))
            self.real[index] = (self.spelled(index, body, ready), ready)
        return shape

    def spelled(self, index, body, ready):
        """The prepared body of a callee, by its name in the capture. A checked call tests its condition first."""
        name, test = Term(f"C.body{index}"), None
        if self.checked:
            name = Term("K.enforce", (name, Term("Requires.rules")))
            inner = self.book.quote(self.book.invoke("Contracts_3a_enforce", (
                self.book.invoke(f"Capture_3a_body{index}", ()), self.book.invoke("Requires_3a_rules", ()))))
            if body != inner:
                if body.name != ".Goose_3a_If" or body.args[1] != inner:
                    raise Unsupported("expected the condition of a call in front of its body")
                test, body, ready = body, inner, ready.args[1]
        if ready != body:
            name = Term("G.expand", (name, Term(".Goose_3a_EmptyEnv")))
        return name if test is None else Term(test.name, (test.args[0], name, test.args[2]))

    def run(self, shape, environment, policy):
        """The states of the source run in front of each call, and the result."""
        self.ends = 0
        return self.follow(self.book.quote(self.book.invoke(EXECUTE, (self.book.unquote(shape), environment, policy))))

    def follow(self, value):
        """The states from a value on, a split on a test if the run can't go on without it, and the result."""
        states = []
        while (call := self.waiting(value)) is not None:
            if len(states) > 200:
                raise Unsupported("the source has too many calls")
            result, fact = self.fact(call)
            states.append((value, call, result, fact))
            value = self.book.quote(self.book.unquote(replaced(value, call, result)))
        if not any(v.startswith("$b") for v in variables(value)):
            return (states, None), value
        test = next((x for t in subterms(value) if t.name == CHOOSE and (x := test_of(t)) and x.name[1:] in self.types), None)
        if test:
            raise Split(test.name[1:])
        known = {"$" + n for n in self.types}
        test = next((x for t in subterms(value) if t.name == CHOOSE and (x := test_of(t)) and x.args and variables(x) <= known), None)
        self.ends += 1
        if test is None or self.ends > 24:
            tests = [t.args[0].pretty()[:200] for t in subterms(value) if t.name == CHOOSE]
            raise Unsupported(f"a call depends on another call without a known result: {', '.join(tests[:3]) or value.pretty()[:900]}")
        while test.name == "Bool.not":
            test, = test.args
        shape, sides = replaced(value, test, Term("$test")), []
        for flag in (".True", ".False"):
            begin = self.book.quote(self.book.unquote(replaced(shape, Term("$test"), Term(flag))))
            sides.append((begin, *self.follow(begin)))
        end = Term(CHOOSE, (good(Term(".Semantics_3a_Bit", (test,))), sides[0][2], sides[1][2]))
        return (states, (value, test, shape, sides)), end

    def waiting(self, value):
        """The next call whose arguments are known."""
        inner = {b for t in subterms(value) if t.name == FUNCTION for b in [t.args[0].name]}
        # A checked cast can guard the next call. Removing it also makes
        # the caller's exact input available to that call's proof.
        if self.conditions:
            for t in subterms(value):
                if t.name == "Semantics_3a_within":
                    test = t.args[0]
                    if not variables(test) & inner and self.conditions.holds(test):
                        return test
        for t in subterms(value):
            if t.name == EXECUTE and re.fullmatch(r"\$b\d+", t.args[0].name) and not variables(t.args[1]) & inner:
                return t
            # A row that the run removes again.
            if (t.name == DROP and t.args[0].name == ".Semantics_3a_Good" and t.args[0].args[0].name == ".Semantics_3a_Table"
                    and t.args[0].args[0].args[0].name == EXTEND and not variables(t) & inner):
                return t
        # A condition of a callee that follows from the entry condition.
        for t in subterms(value) if self.conditions else ():
            if t.name == CHOOSE and (test := test_of(t)) is not None and not variables(test) & inner and self.conditions.holds(test):
                return test
        # A choice by a flag that a later call depends on.
        if inner and any(v.startswith("$b") for v in variables(value)):
            return next((t for t in subterms(value) if t.name == CHOOSE and not variables(t) & inner and self.callees.direct(t)[0]), None)
        return None

    def general(self, here, result, flags=(), proof=None, needs=(), other=()):
        """A lemma on a call for any code so far, applied to the code of this call.

        A need is a name, a statement on a term and its proof. The proof of
        the lemma can use the name. Others are terms that the callee never
        looks into, each with a name and its type.
        """
        fixed = {term: Term("$" + name) for name, term, _ in other}
        names = {part: name for part, name in written((exchanged(here, {t: x for t, x in fixed.items() if x.name == "$outer"}),)).items() if part not in fixed}
        rename = lambda x: exchanged(x, {**names, **fixed})
        call, value = rename(here), rename(result)
        types = typed(self.types, names, (call, value)) | {name: kind for name, _, kind in other}
        given = ({n: n for n in types} | {name.name[1:]: part.pretty() for part, name in names.items()}
                 | {name: term.pretty() for name, term, _ in other})
        types |= {name: f"{{Event.fits({rename(term).pretty()}) == True{{}} : Bool}}" for name, term, _ in needs}
        text = proof(rename) if proof else "{==}"
        key = call, value, text, tuple(types)
        if key not in self.shared:
            lemma = self.callees.lemma(types, f"{{{call.pretty()} ==\n   {value.pretty()} : S.Value}}", flags, text)
            self.shared[key] = lemma.split("(")[0]
        return f"{self.shared[key]}({', '.join([*given.values(), *(known for _, _, known in needs)])})"

    def fact(self, call):
        if call.name == DROP:
            self.callees.popped = True
            xs, cells = call.args[0].args[0].args[0].args
            return good(Term(".Semantics_3a_Table", (xs,))), f"Popped.dropped({xs.pretty()},{cells.pretty()})"
        if call.name not in (CHOOSE, EXECUTE):
            proof = self.conditions.holds(call)
            return Term(".True"), self.callees.lemma({**self.types, **self.conditions.given}, f"{{{call.pretty()} == True{{}} : Bool}}", [], proof)
        if call.name == CHOOSE:
            result, flags = self.callees.direct(call)
            return result, self.general(call, result, flags)
        hole, environment, policy = call.args
        index = int(hole.name[2:])
        name = self.functions[index][0]
        spelled, ready = self.real[index]
        here = replaced(call, hole, spelled)
        if name in ACCESSES:
            slots = self.parameters[index]
            record, slot = bound(environment, slots[0]), bound(environment, slots[1])
            events, enabled, code, params = (member(record, i) for i in (0, 1, 2, 25))
            values = [x.args[0] for x in (events, enabled, code, params, slot)]
            result = access(*values[:4], ACCESSES[name], values[4])
            tag, outer, inner = ACCESSES[name], environment, set(slots)
            while inner:
                inner.discard(outer.args[0].args[0])
                outer = outer.args[2]
            other = [("outer", outer, "G.Env"), ("rows", values[0], ROWS), ("code", values[2], BYTES), ("slot", values[4], "Nat")]
            # A known number also stands in other places of the call.
            other = [item for item in other if item[1].name != "#"]
            if self.conditions:
                length = Term("Semantics_3a_count", (values[2],))
                needs = [("small", length, self.conditions.fits(length)), ("fits", values[4], self.conditions.fits(values[4]))]
                return result, self.general(here, result, (), lambda rename: self.conditions.access(
                    [rename(x) for x in values], tag, rename(here), self.checked), needs, other)
            return result, self.general(here, result, (), lambda rename: f"N.registered({','.join(rename(x).pretty() for x in values)},{tag}n)", (), other)
        result, flags = self.callees.direct(replaced(call, hole, ready))
        if result is None and name == "wa_const":
            buffer, value = (bound(environment, slot) for slot in self.parameters[index])
            code, wide = buffer.args[0], self.callees.wide()
            result = constant(code, value.args[0], wide)
            return result, self.general(here, result, (), lambda rename: (
                f"Constant.source({','.join(rename(x).pretty() for x in (code, value.args[0], wide))})"))
        if result is None and name == "wb_op":
            buffer, tag, value = (bound(environment, slot).args[0] for slot in self.parameters[index])
            byte = self.book.quote(self.book.invoke("Bits_3a_low", (self.book.unquote(number(8)), self.book.unquote(tag))))
            result = instruction(buffer, byte, value)
            return result, self.general(here, result, (), lambda rename: (
                f"IM.instruction({','.join(rename(x).pretty() for x in (buffer, tag, value))})"))
        if result is None:
            # The body runs through by itself, up to tests that the caller's run splits on.
            result, flags = self.book.quote(self.book.unquote(replaced(call, hole, ready))), ()
            if self.conditions and not self.callees.ended(result):
                guarded = self.guarded(here, result)
                if guarded:
                    return guarded
            if not self.callees.ended(result):
                raise Unsupported(f"no result is known for the call of {name}: {result.pretty()[:1500]}")
        return result, self.general(here, result, flags)

    def guarded(self, call, value):
        """Run past checked arithmetic using the caller's entry tests."""
        steps = []
        seen = set()
        while not self.callees.ended(value):
            test = next((t for t in subterms(value) if t.name == "Semantics_3a_safe"
                         and t not in seen and self.conditions.holds(t)), None)
            if test is None:
                return None
            seen.add(test)
            shape = replaced(value, test, Term("$_"))
            steps.append((test, shape, self.conditions.holds(test)))
            value = self.book.quote(self.book.unquote(replaced(value, test, Term(".True"))))
        proof = "".join(
            f"%Equal.sym(Bool,{test.pretty()},True{{}},{ok}) : {{{shape.pretty()} == {value.pretty()} : S.Value}}\n  "
            for test, shape, ok in steps)
        statement = f"{{{call.pretty()} == {value.pretty()} : S.Value}}"
        return value, self.callees.lemma({**self.types, **self.conditions.given}, statement, [], proof + "{==}")

    def lemmas(self, run, value, prefix, begin):
        """The run of the shape with the real callees ends in the given value.

        Between two calls the bodies are variables, so no comparison opens them.
        """
        types, args = self.types, ", ".join(self.types)
        binds = ", ".join(f"+{n}: {t}" for n, t in types.items())
        holes = {Term(f"$b{i}"): spelled for i, (spelled, _) in self.real.items()}
        bodies = "".join(f", +{h.name[1:]}: G.Expr" for h in holes)
        given = "".join(f", {spelled.pretty()}" for spelled in holes.values())
        (states, split), proof, helpers = run, "{==}", []
        if split:
            before, test, shape, sides = split
            proofs = []
            for (first, more, end), part in zip(sides, ("yes", "no")):
                added, known = self.lemmas(more, end, f"{prefix}_{part}", None)
                helpers += added
                proofs.append(known)
            told = [f"{part}: {{{first.pretty()} ==\n     {end.pretty()} : S.Value}}" for (first, _, end), part in zip(sides, ("yes", "no"))]
            both = Term(CHOOSE, (good(Term(".Semantics_3a_Bit", (Term("$test"),))), *value.args[1:]))
            helpers.append(
                f"def {prefix}_split({binds}{bodies}, +test: Bool,\n    {told[0]},\n    {told[1]}) ->\n"
                f"  {{{shape.pretty()} ==\n   {both.pretty()} : S.Value}}:\n"
                f"  match test:\n    case True{{}}: yes\n    case False{{}}: no")
            proof = f"{prefix}_split({args}{given}, {test.pretty()},\n    {proofs[0]},\n    {proofs[1]})"
        for n in reversed(range(len(states))):
            state, call, result, fact = states[n]
            after = states[n + 1][0] if n + 1 < len(states) else split[0] if split else value
            kind = "S.Value" if call.name in (CHOOSE, EXECUTE, DROP) else "Bool"
            helpers.append(
                f"def {prefix}{n}({binds}{bodies},\n    ran: {{{result.pretty()} == {call.pretty()} : {kind}}},\n"
                f"    rest: {{{after.pretty()} ==\n     {value.pretty()} : S.Value}}) ->\n"
                f"  {{{state.pretty()} ==\n   {value.pretty()} : S.Value}}:\n"
                f"  %ran : {{{replaced(state, call, Term('$_')).pretty()} ==\n   {value.pretty()} : S.Value}}\n  rest")
            real = call
            for hole, spelled in holes.items():
                real = replaced(real, hole, spelled)
            here = exchanged(state, holes)
            wide = {**types, **(self.conditions.given if self.conditions else {})}
            told = ", ".join(f"+{n}: {t}" for n, t in wide.items())
            helpers.append(
                f"def {prefix}_from{n}({told}) ->\n  {{{here.pretty()} ==\n   {value.pretty()} : S.Value}}:\n"
                f"  {prefix}{n}({args}{given},\n    Equal.sym({kind},{real.pretty()},{result.pretty()},{fact}),\n    {proof})")
            proof = f"{prefix}_from{n}({', '.join(wide)})"
        if begin and (states or split):
            first = states[0][0] if states else split[0]
            helpers.append(
                f"def {prefix}_begun({binds}{bodies},\n    rest: {{{first.pretty()} ==\n     {value.pretty()} : S.Value}}) ->\n"
                f"  {{{begin} ==\n   {value.pretty()} : S.Value}}:\n  rest")
            proof = f"{prefix}_begun({args}{given},\n    {proof})"
        return helpers, proof


def shortened(value, types, helpers):
    """The end of a run with an inlined instruction as one value, and a proof that it is the same.

    The compiled code stores a short number itself. A long one goes to
    the number writer, whose bytes then name the instruction.
    """
    if value.name != CHOOSE:
        return value, None
    test, yes, no = value.args
    if yes.name == CHOOSE and yes.args[1].name == ".Semantics_3a_Good" and (
            found := next((t for t in subterms(yes.args[1]) if t.name == JOINED and t.args[1].name == ENCODED), None)):
        (code, tag), number_ = found.args[0].args, found.args[1].args[1].args[1]
        record = yes.args[1].args[0]
        # A function that writes no event changes the buffer alone, or first.
        plain = any(member(record, i) is None for i in (0, 1, 25))
        if plain and (record.name != ".Semantics_3a_Field" or found not in record.args[1].args):
            return value, None
        rows, on, params = (None,) * 3 if plain else (member(record, i).args[0] for i in (0, 1, 25))
        end = replaced(yes.args[1], found, Term("Semantics_3a_concat", (code, Term(".Con", (tag.args[0], Term(UNSIGNED, (number_,)))))))
        binds, name = ", ".join(f"+{n}: {t}" for n, t in types.items()), f"instruction{len(helpers)}"
        given = ",".join(x.pretty() for x in ((record.args[0], record.args[2]) if plain else (rows, on, params)) + (code, tag.args[0], number_))
        lemma = "PC" if plain else "CM"
        helpers.append(f"def {name}({binds}) ->\n  {{{value.pretty()} ==\n   {end.pretty()} : S.Value}}:\n"
                       f"  {lemma}.instruction({given},{yes.args[1].pretty()},{lemma}.slowly({given}))")
        return end, f"{name}({', '.join(types)})"
    (a, first), (b, second) = shortened(yes, types, helpers), shortened(no, types, helpers)
    if not first and not second:
        return value, None
    return Term(CHOOSE, (test, a, b)), (f"P.both({','.join(x.pretty() for x in (test, yes, a, no, b))},{first or '{==}'},{second or '{==}'})")


def parameters(tree, functions, found):
    """The names of each callee's parameters in the captured tree."""
    if tree.name == "#" or not tree.args:
        return found
    if tree.name == ".Goose_3a_Call" and tree.args[0].args[0] not in found:
        index, body, slots = tree.args[0].args[0], tree.args[1], []
        for _ in range(functions[index][1]):
            slots.append(body.args[0].args[0])
            body = body.args[2]
        found[index] = slots
    for x in tree.args:
        parameters(x, functions, found)
    return found


def branched(book, value, types, prefix, helpers):
    """The value with its open tests in front, and a proof that it is the same value."""
    if open_tests(value):
        return value, None
    # Only the test moves outside the enclosing expression. Its arms can
    # contain local bindings and erased type arguments such as List<&2,Nat>.
    inner = next((t for t in subterms(value) if t.name == CHOOSE and test_of(t) is not None
                  and all(v[1:] in types for v in variables(test_of(t)))), None)
    if inner is None:
        return value, None
    test, hole = test_of(inner), Term("$test")
    shape, ends = replaced(value, test, hole), []
    for flag in (".True", ".False"):
        ends.append(branched(book, book.quote(book.unquote(replaced(shape, hole, Term(flag)))), types, prefix, helpers))
    end = Term(CHOOSE, (good(Term(".Semantics_3a_Bit", (test,))), ends[0][0], ends[1][0]))
    name = f"{prefix}_branch{len(helpers)}"
    binds = "".join(f"+{n}: {t}, " for n, t in types.items())
    cases = "\n".join(f"    case {flag}{{}}: {proof or '{==}'}" for flag, (_, proof) in zip(("True", "False"), ends))
    helpers.append(f"def {name}({binds}+test: Bool) ->\n  {{{shape.pretty()} ==\n   {replaced(end, end.args[0], good(Term('.Semantics_3a_Bit', (hole,)))).pretty()} : S.Value}}:\n"
                   f"  match test:\n{cases}")
    return end, f"{name}({', '.join([*types, test.pretty()])})"


def open_tests(value):
    """Whether every choice of a value stands in front."""
    if value.name == CHOOSE and test_of(value) is not None:
        return all(map(open_tests, value.args[1:]))
    return all(t.name != CHOOSE for t in subterms(value))


def test_of(choice):
    """The open test of a choice."""
    test = choice.args[0]
    if test.name == ".Semantics_3a_Good" and test.args[0].name == ".Semantics_3a_Bit":
        return test.args[0].args[0]
    return None


def source(book, callees, names, types, policy, conditions=None, checked=False, name="source", known=None):
    """A proof that the captured body has the returned value."""
    known = known or {}
    environment = book.invoke("Capture_3a_inputs", tuple(book.unquote(known.get(n, Term("$" + n))) for n in names))
    tree, spelled = book.invoke("Capture_3a_tree", ()), Term("C.tree")
    if checked:
        tree = book.invoke("Contracts_3a_enforce", (tree, book.invoke("Requires_3a_rules", ())))
        spelled = Term("K.enforce", (spelled, Term("Requires.rules")))
    tree = book.quote(tree)
    body = Body(book, callees, names, conditions, checked)
    body.types = types
    body.parameters = parameters(tree, body.functions, {})
    shape = body.prepared(tree, environment)
    whole = {**types, **(conditions.given if conditions else {})}
    binds, args = ", ".join(f"+{n}: {t}" for n, t in whole.items()), ", ".join(whole)

    def evaluated(known):
        return f"G.eval({spelled.pretty()},C.inputs({', '.join(known[n].pretty() if n in known else n for n in names)}),{policy.pretty()})"

    try:
        states, value = body.run(shape, environment, book.unquote(policy))
    except Split as split:
        # Follow each outcome of the test on its own.
        helpers, values = [], []
        for part, flag in (("yes", ".True"), ("no", ".False")):
            more, _, end = source(book, callees, names, types, policy, conditions, checked, f"{name}_{part}", {**known, split.name: Term(flag)})
            helpers += more
            values.append(end)
        value = Term(CHOOSE, (good(Term(".Semantics_3a_Bit", (Term("$" + split.name),))), *values))
        yes, no = (x.pretty() for x in values)
        helpers += [
            f"def {name}_sides(test: Bool, -run: @-b:Bool -> S.Value, +a: S.Value, +c: S.Value, yes: {{run(True{{}}) == a : S.Value}}, no: {{run(False{{}}) == c : S.Value}}) ->\n"
            f"  {{run(test) == S.choose(S.bit(test),a,c) : S.Value}}:\n  match test:\n    case True{{}}: yes\n    case False{{}}: no",
            f"def {name}_run({binds}) ->\n  {{{evaluated(known)} ==\n   {value.pretty()} : S.Value}}:\n"
            f"  {name}_sides({split.name},b => {evaluated({**known, split.name: Term('$b')})},\n    {yes},\n    {no},\n"
            f"    {name}_yes_run({args}),{name}_no_run({args}))"]
        return finished(book, helpers, value, types, name, args, binds, evaluated(known))
    given = f"C.inputs({', '.join(known[n].pretty() if n in known else n for n in names)})"
    helpers, proof = body.lemmas(states, value, name, f"G.execute({shape.pretty()},{given},{policy.pretty()})")
    real = shape
    for index, (body_name, _) in body.real.items():
        real = replaced(real, Term(f"$b{index}"), body_name)
    helpers += [
        f"def {name}_prepared(+env: G.Env) ->\n  {{G.prepare({spelled.pretty()},env) == {real.pretty()} : G.Expr}}:\n  {{==}}",
        f"def {name}_run({binds}) ->\n  {{{evaluated(known)} ==\n   {value.pretty()} : S.Value}}:\n"
        f"  %Equal.sym(G.Expr,G.prepare({spelled.pretty()},{given}),{real.pretty()},{name}_prepared({given})) :\n"
        f"    {{G.execute(_,{given},{policy.pretty()}) ==\n     {value.pretty()} : S.Value}}\n  {proof}"]
    if known:
        return helpers, f"{name}_run({args})", value
    return finished(book, helpers, value, types, name, args, binds, evaluated(known))


def finished(book, helpers, value, types, name, args, binds, evaluated):
    """The run with its open tests in front."""
    simple = {n: t for n, t in types.items() if n != "allowed"}
    end, same = branched(book, value, simple, name, helpers)
    if same is None:
        return helpers, f"{name}_run({args})", value
    helpers.append(
        f"def {name}_result({binds}) ->\n  {{{evaluated} ==\n   {end.pretty()} : S.Value}}:\n"
        f"  Equal.trans(S.Value,{evaluated},\n    {value.pretty()},\n    {end.pretty()},\n"
        f"    {name}_run({args}),\n    {same})")
    return helpers, f"{name}_result({args})", end


LIMIT = "Z.weight(31n)"


class Conditions:
    """The entry condition of a function, split into the facts that its callees need."""

    def __init__(self, book, names, types, writer):
        self.book, self.types, self.helpers = book, types, []
        environment = book.invoke("Capture_3a_inputs", tuple(Term("$" + n) for n in names))
        value = book.quote(book.invoke("Goose_3a_eval", (
            book.invoke("Requires_3a_entry", ()), environment, wrap("Semantics_3a_Exact"))))
        self.value, self.stages = value, None
        try:
            self.tests = self.split(value)
        except Unsupported:
            # A later test can use an arithmetic result that only exists
            # once an earlier test has established that it fits.
            self.tests, self.stages = self.dependent(value)
        inputs = f"C.inputs({', '.join(names)})"
        self.given = {"allowed": f"{{G.eval(Requires.entry(),{inputs},S.Exact{{}}) == S.bit(True{{}}) : S.Value}}"}
        self.binds = ", ".join(f"+{n}: {t}" for n, t in {**types, **self.given}.items())
        self.args = ", ".join([*types, *self.given])
        if self.stages is not None:
            self.project_stages()
        else:
            self.project()
        self.buffer = writer
        self.sizes, self.proved, self.rooms = 0, {}, {}

    def split(self, value):
        """The tests that all have to hold, in order."""
        no = good(Term(".Semantics_3a_Bit", (Term(".False"),)))
        if value.name == "Semantics_3a_choose" and value.args[2] == no:
            return self.split(value.args[0]) + self.split(value.args[1])
        if value.name == ".Semantics_3a_Good" and value.args[0].name == ".Semantics_3a_Bit":
            return [value.args[0].args[0]]
        raise Unsupported("the entry condition is not a list of tests")

    def dependent(self, value):
        """Read a conjunction in order, reducing each tail under its head."""
        no = good(Term(".Semantics_3a_Bit", (Term(".False"),)))
        yes = good(Term(".Semantics_3a_Bit", (Term(".True"),)))
        tests, stages = [], []
        while value != yes:
            head = value.args[0] if value.name == CHOOSE and value.args[2] == no else value
            if head.name != ".Semantics_3a_Good" or head.args[0].name != ".Semantics_3a_Bit":
                raise Unsupported("the next entry test needs a value that is still unknown")
            test = head.args[0].args[0]
            if test.name in (".False", ".True") or test in tests:
                raise Unsupported("the entry condition does not advance to another test")
            tests.append(test)
            stages.append(value)
            value = self.book.quote(self.book.unquote(replaced(value, test, Term(".True"))))
        return tests, stages

    def project_stages(self):
        """Prove each head, then use its equality to justify the reduced tail."""
        inputs = ", ".join(self.types)
        params = ", ".join(f"+{name}: {kind}" for name, kind in self.types.items())
        proof = f"Token.yes({self.value.pretty()},allowed)"
        for i, (test, value) in enumerate(zip(self.tests, self.stages)):
            shape = replaced(value, test, Term("$t"))
            self.helpers += [
                f"def held{i}({params}, +t: Bool, ok: Token.Active({shape.pretty()})) ->\n"
                "  {t == True{} : Bool}:\n  match t:\n    case True{}: {==}\n    case False{}: match ok:",
                f"def test{i}({self.binds}) ->\n  {{{test.pretty()} == True{{}} : Bool}}:\n"
                f"  held{i}({inputs},{test.pretty()},{proof})"]
            if i + 1 < len(self.stages):
                context = replaced(value, test, Term("$_"))
                self.helpers.append(
                    f"def rest{i}({self.binds}) -> Token.Active({self.stages[i+1].pretty()}):\n"
                    f"  %test{i}({self.args}) : Token.Active({context.pretty()})\n  {proof}")
                proof = f"rest{i}({self.args})"

    def project(self):
        """A lemma for each test."""
        tests = self.tests
        if len(tests) == 1:
            self.helpers.append(f"def test0({self.binds}) ->\n  {{{tests[0].pretty()} == True{{}} : Bool}}:\n  Room.holds({tests[0].pretty()},allowed)")
            return
        letters = [f"t{i}" for i in range(len(tests))]
        shape = self.value
        for name, test in zip(letters, tests):
            shape = replaced(shape, test, Term("$" + name))
        cases = [f"    case {' '.join(['True{}'] * len(tests))}: {{==}}"]
        for i in reversed(range(len(tests))):
            cases.append(f"    case {' '.join(['True{}'] * i + ['False{}'] + ['_'] * (len(tests) - i - 1))}: match ok:")
        for i, test in enumerate(tests):
            self.helpers += [
                f"def held{i}({', '.join('+' + x + ': Bool' for x in letters)}, ok: Token.Active({shape.pretty()})) ->\n"
                f"  {{t{i} == True{{}} : Bool}}:\n  match {' '.join(letters)}:\n" + "\n".join(cases),
                f"def test{i}({self.binds}) ->\n  {{{test.pretty()} == True{{}} : Bool}}:\n"
                f"  held{i}({', '.join(x.pretty() for x in tests)},Token.yes({self.value.pretty()},allowed))"]

    def fitting(self, value):
        """The position of the test that a number fits in 32 bits."""
        wanted = self.fitted(value)
        return self.tests.index(wanted) if wanted in self.tests else None

    def fits(self, value):
        """A proof that a slot or the length of a buffer fits."""
        at = self.fitting(value)
        if at is not None:
            return f"test{at}({self.args})"
        if value.name == "#" and value.args[0] < 256:
            return "{==}"
        if value.name != "Semantics_3a_count":
            raise Unsupported(f"no condition says that {value.pretty()} fits in 32 bits")
        spare, proof = self.room(value.args[0])
        return f"Room.fits({value.pretty()},Room.start({spare}n,{value.pretty()},{LIMIT},{proof}))"

    @staticmethod
    def bound(test):
        """The bytes that a test asks for behind a length."""
        if test.name != "Bool.not" or test.args[0].name != "Signed_3a_high" or test.args[0].args[0] != number(31):
            return None
        total, spare = test.args[0].args[1], 0
        while total.name == ".Succ":
            total, spare = total.args[0], spare + 1
        if total.name == "Nat.add" and total.args[0].name == "#":
            spare, total = spare + total.args[0].args[0], total.args[1]
        return spare, total

    def holds(self, test):
        """A proof that a callee's condition holds, or nothing."""
        if test not in self.proved:
            self.proved[test] = self.follows(test)
        return self.proved[test]

    def follows(self, test):
        if test in self.tests:
            return f"test{self.tests.index(test)}({self.args})"
        if test.name == "Bool.or" and (proof := self.holds(test.args[1])):
            # The signed conversion accepts nonnegative small numbers
            # directly. A signed round trip suffices for either sign.
            if FITS_EITHER not in self.helpers:
                self.helpers.append(FITS_EITHER)
            return f"fits_either({test.args[0].pretty()},{test.args[1].pretty()},{proof})"
        try:
            if (found := self.bound(test)) and found[1].name == "Semantics_3a_count":
                spare, proof = self.room(found[1].args[0])
                if spare < found[0]:
                    return None
                length = found[1].pretty()
                rest = f"Constant.spent({spare - found[0]}n,{found[0]}n,{length},{spare}n,{LIMIT},{{==}},{proof})"
                whole = f"Nat.add({found[0]}n,{length})"
                return f"Constant.allowed({whole},Room.start({spare - found[0]}n,{whole},{LIMIT},{rest}))"
            if test.name == "Cmp.is__eq" and test.args[0].name == "Nat.cmp" and self.fitted(test.args[0].args[1]) == test:
                return self.fits(test.args[0].args[1])
        except Unsupported:
            pass
        return self.after_append(test)

    def after_append(self, test):
        """Relate a length read by a later call to the original length plus one."""
        for current in subterms(test):
            if current.name != "Semantics_3a_rows" or current.args[0].name != EXTEND:
                continue
            rows, cells = current.args[0].args
            length = Term(current.name, (rows,))
            guard = Term("Bool.not", (Term("Signed_3a_high", (number(31), length)),))
            if guard not in self.tests:
                continue
            next_length = Term("Semantics_3a_sum", (number(64), length, number(1)))
            reduced = self.book.quote(self.book.unquote(replaced(test, current, next_length)))
            if not (proof := self.holds(reduced)):
                continue
            if ONE_MORE not in self.helpers:
                self.helpers.append(ONE_MORE)
            link = f"one_more({rows.pretty()},{cells.pretty()},{self.holds(guard)})"
            context = replaced(test, current, Term("$_"))
            name = f"held_after{len(self.helpers)}"
            self.helpers.append(
                f"def {name}({self.binds}) ->\n  {{{test.pretty()} == True{{}} : Bool}}:\n"
                f"  %Equal.sym(Nat,{current.pretty()},{next_length.pretty()},{link}) : "
                f"{{{context.pretty()} == True{{}} : Bool}}\n  {proof}")
            return f"{name}({self.args})"
        return None

    @staticmethod
    def fitted(value):
        """The test that a number fits in 32 bits."""
        bits = Term("Bits_3a_low", (number(32), value))
        return Term("Cmp.is__eq", (Term("Nat.cmp", (Term("Bits_3a_extend", (number(31), number(32), bits)), value)),))

    def room(self, code):
        """The bytes that may still follow, and a lemma that they fit."""
        if code not in self.rooms:
            left, proof = self.fresh_room(code)
            name = f"room{len(self.rooms)}"
            self.helpers.append(f"def {name}({self.binds}) ->\n  Z.Below(Nat.add({left}n,S.count({code.pretty()})),{LIMIT}):\n  {proof}")
            self.rooms[code] = left, f"{name}({self.args})"
        return self.rooms[code]

    def fresh_room(self, code):
        parts = {"Semantics_3a_concat": "written_part", "Semantics_3a_joined": "joined_part"}
        if code.name in parts:
            before, added = code.args
            spare, proof = self.room(before)
            size, short = self.size(added)
            if size > spare:
                raise Unsupported("the entry condition leaves too few bytes for the code")
            left = spare - size
            return left, (f"Constant.{parts[code.name]}({before.pretty()},{added.pretty()},{size}n,{left}n,{spare}n,{LIMIT},"
                          f"{{==}},{short},{proof})")
        length = Term("Semantics_3a_count", (code,))
        for i, test in enumerate(self.tests):
            if found := self.bound(test):
                spare, total = found
                if total == length:
                    whole = f"Nat.add({spare}n,{length.pretty()})"
                    return spare, f"Constant.bounded({whole},test{i}({self.args}))"
        raise Unsupported("no condition bounds the length of the code: " + "; ".join(t.pretty() for t in self.tests))

    def size(self, added):
        """The most bytes that a call adds, and a proof of it."""
        items = elements(added)
        if items is not None:
            return len(items), "Unit{}"
        if added.name == ".Con" and added.args[1].name == UNSIGNED:
            return 11, f"Room.access_size({added.args[0].pretty()},{added.args[1].args[0].pretty()})"
        if added.name == ".Con" and added.args[1].name == DIGITS:
            return 11, f"Constant.size({', '.join(x.pretty() for x in added.args[1].args)})"
        if added.name == "Bool.pick":
            _, flag, yes, no = added.args
            most = max(self.size(yes)[0], self.size(no)[0])
            if elements(yes) is not None and elements(no) is not None and flag.name.startswith("$"):
                name, self.sizes = f"size{self.sizes}", self.sizes + 1
                self.helpers.append(f"def {name}({flag.name[1:]}: Bool) -> Z.Below(S.count({added.pretty()}),{most + 1}n):\n"
                                    f"  match {flag.name[1:]}:\n    case True{{}}: Unit{{}}\n    case False{{}}: Unit{{}}")
                return most, f"{name}({flag.name[1:]})"
        raise Unsupported("the size of an added part is not known: " + added.pretty()[:200])

    def access(self, values, tag, here, checked):
        """A proof of the result of an access, from the facts that its numbers fit."""
        events, enabled, code, params, slot = values
        length = Term("Semantics_3a_count", (code,))
        texts = [x.pretty() for x in values]
        a, b = f"Event.fits({length.pretty()})", f"Event.fits({slot.pretty()})"
        ok = f"fitting({length.pretty()},{slot.pretty()},small,fits)"
        told = Term("N.accessed", (events, enabled, params, code, number(tag), slot))
        read = f"I.read({','.join(texts)},{tag}n,{ok},{{==}})"
        if not checked:
            return read
        active = f"I.access({params.pretty()},{slot.pretty()})"
        return (f"Equal.trans(S.Value,{here.pretty()},I.source({events.pretty()},{active},{enabled.pretty()},{code.pretty()},{tag}n,{slot.pretty()}),{told.pretty()},\n"
                f"    N.guarded({a},{b},{active},{enabled.pretty()},{events.pretty()},I.row({events.pretty()},{code.pretty()},{tag}n,{slot.pretty()}),"
                f"S.bind(Parts.cast({tag}n),+v => IM.op({code.pretty()},v,{slot.pretty()})),Token.yes(Event.both({a},{b}),{ok})),\n    {read})")


TOTAL = """import ./Contracts.bend as K
import ./Event.bend as Event
import ./EventInstruction.bend as I
import ./EmissionRoom.bend as Room
import ./Model.bend as Model
import ./Query.bend as Q
import ./Requires.bend as Requires
import ./Token.bend as Token
"""
ONE_MORE = """def low(t: Bool, ok: {Bool.not(t) == True{} : Bool}) -> {t == False{} : Bool}:
  match t:
    case True{}: Empty.absurd({True{} == False{} : Bool},Enlarge.conflict(ok))
    case False{}: {==}

def one_more(+xs: List<&2, List<&2, Nat>>, +cells: List<&2, S.Cell>,
             +ok: {Bool.not(Z.high(31n,S.rows(xs))) == True{} : Bool}) ->
  {S.rows(S.extend_cells(xs,cells)) == S.sum(64n,S.rows(xs),1n) : Nat}:
  +n = S.rows(xs)
  Equal.trans(Nat,S.rows(S.extend_cells(xs,cells)),1n+n,S.sum(64n,n,1n),J.length(xs,cells),
    Equal.sym(Nat,S.sum(64n,n,1n),1n+n,Enlarge.successor(63n,n,Enlarge.above(32n,31n,n,low(Z.high(31n,n),ok)))))"""
FITS_EITHER = """def fits_either(a: Bool, +b: Bool, ok: {b == True{} : Bool}) ->
  {Bool.or(a,b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok"""
FITTING = """def fitting(+n: Nat, +slot: Nat, small: {Event.fits(n) == True{} : Bool}, fits: {Event.fits(slot) == True{} : Bool}) ->
  {Event.both(Event.fits(n),Event.fits(slot)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Event.fits(slot),True{},fits) : {Event.both(Event.fits(n),_) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Event.fits(n),True{},small) : {Event.both(_,True{}) == S.bit(True{}) : S.Value}
  {==}"""
CHOICES = """def choice(test: Bool, +x: S.Atom, +y: S.Atom) ->
  {S.choose(S.bit(test),S.Good{x},S.Good{y}) == S.Good{Bool.pick(S.Atom,test,x,y)} : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def branches(+test: Bool, +a: S.Value, +c: S.Value, +x: S.Atom, +y: S.Atom, yes: {a == S.Good{x} : S.Value}, no: {c == S.Good{y} : S.Value}) ->
  {S.choose(S.bit(test),a,c) == S.Good{Bool.pick(S.Atom,test,x,y)} : S.Value}:
  %Equal.sym(S.Value,a,S.Good{x},yes) : {S.choose(S.bit(test),_,c) == S.Good{Bool.pick(S.Atom,test,x,y)} : S.Value}
  %Equal.sym(S.Value,c,S.Good{y},no) : {S.choose(S.bit(test),S.Good{x},_) == S.Good{Bool.pick(S.Atom,test,x,y)} : S.Value}
  choice(test,x,y)"""


def settled(value):
    """The answer behind the tests that are left, and a proof that the value is this answer."""
    if value.name == ".Semantics_3a_Good":
        return value.args[0].pretty(), "{==}"
    if value.name == "Semantics_3a_choose" and value.args[0].name == ".Semantics_3a_Good" and value.args[0].args[0].name == ".Semantics_3a_Bit":
        test = value.args[0].args[0].args[0].pretty()
        (x, yes), (y, no) = settled(value.args[1]), settled(value.args[2])
        return (f"Bool.pick(S.Atom,{test},{x},{y})",
                f"branches({test},{value.args[1].pretty()},{value.args[2].pretty()},{x},{y},{yes},{no})")
    raise Unsupported("the conditions do not rule out every fault: " + value.pretty()[:300])


def total(book, capture, callees, names, types, checks):
    """The definitions that every allowed input has an answer, also with the callees' conditions checked."""
    exact = Term(".Semantics_3a_Exact")
    conditions = Conditions(book, names, types, None)
    given = f"C.inputs({', '.join(names)})"
    args, binds = conditions.args, conditions.binds
    plain, result, value = source(book, callees, names, types, exact, conditions, False, "plain")
    parts = [FITTING, CHOICES]
    answer, proof = settled(value)
    flags = [n for n in names if types[n] == "Bool"][len([n for n in names if types[n] == "Bool"]) - len(capture.globals):]
    simple = ", ".join(f"+{n}: {t}" for n, t in types.items())
    cases = "\n".join(f"    case {' '.join(x + '{}' for x in case)}: {{==}}" for case in product(("True", "False"), repeat=len(flags)))
    same = f"  match {' '.join(flags)}:\n{cases}" if flags else "  {==}"
    before = f"G.eval(C.tree(),{given},S.Exact{{}})"
    model = f"Model.run({', '.join(names)})"
    after = [
        f"def modelled({simple}) ->\n  {{{model} == {before} : S.Value}}:\n{same}",
        f"def answer({simple}) -> S.Atom:\n  {answer}",
        f"def answered({binds}) ->\n  {{{model} == S.Good{{answer({', '.join(names)})}} : S.Value}}:\n"
        f"  Equal.trans(S.Value,{model},{before},S.Good{{answer({', '.join(names)})}},modelled({', '.join(names)}),\n"
        f"    Equal.trans(S.Value,{before},{value.pretty()},S.Good{{answer({', '.join(names)})}},\n      {result},\n      {proof}))"]
    calls = None
    if checks:
        checked, second, other = source(book, callees, names, types, exact, conditions, True, "checked")
        if other != value:
            raise Unsupported("a callee's condition can fail")
        tree = f"G.eval(K.enforce(C.tree(),Requires.rules()),{given},S.Exact{{}})"
        plain += checked
        calls = (f"Equal.trans(S.Value,{tree},{value.pretty()},{before},\n    {second},\n"
                 f"    Equal.sym(S.Value,{before},{value.pretty()},{result}))")
    if ONE_MORE in conditions.helpers:
        parts.insert(0, "import ./NodeLinks.bend as J\nimport ./Enlarge.bend as Enlarge")
    return ([*parts, *conditions.helpers, *callees.helpers, *plain, *after],
            f"(answer({', '.join(names)}),answered({args}))", calls)
