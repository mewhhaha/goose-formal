"""Compute candidate case splits on open terms in Bend's exported data fragment.

These reductions never enter the verifier. Their sole output is a proposal
for an ordinary Bend proof. A failed conversion or a wrong guess leaves the
original laws unproved. Unsupported terms and resource limits stop search.
"""

import re
from dataclasses import dataclass
from functools import lru_cache
from operator import is_


class Unsupported(ValueError):
    pass


class Outgrown(Unsupported):
    """The search used up its steps. More of them may be enough."""


# Only the data and function fragment emitted for a closed interpreter.
# Quantities and type annotations are irrelevant to finding a candidate.
TOKEN = re.compile(r"λ|=>|->|\(,\)|\(\)|[\w.]+|\S", re.ASCII)


class Reader:
    def __init__(self, src):
        if len(src) > 20_000_000:
            raise Unsupported("declaration too large for branch search")
        self.items = TOKEN.findall(src)
        self.pos = 0

    def take(self, expected=None):
        token = self.items[self.pos]
        self.pos += 1
        if expected is not None and token != expected:
            raise Unsupported(
                f"expected {expected}, got {token} at {self.items[self.pos - 6 : self.pos + 5]}"
            )
        return token

    def peek(self):
        return self.items[self.pos]

    def read(self):
        t = self.take()
        while t in ("+", "-"):
            t = self.take()
        if t == "λ":
            if self.peek() != "{":
                x = self.read()
                self.take("=>")
                return "bind", x[1], self.read()
            self.take("{")
            pat = self.take()
            if pat == "}":
                return ("impossible",)
            self.take(":")
            branch = self.read()
            if pat == "(,)":
                self.take("}")
                return "pair_match", branch
            self.take(";")
            fallback = self.read()
            self.take("}")
            return "test", pat, branch, fallback
        if t == "!":
            x = self.read()
            self.take("=")
            v = self.read()
            self.take(";")
            return "let", x[1], v, self.read()
        if t == "{":
            v = self.read()
            self.take(":")
            self.read()
            self.take("}")
            return v
        if t == "(":
            f = self.read()
            if self.peek() == ",":
                self.take(",")
                rest = self.read()
                self.take(")")
                return "pair", f, rest
            args = []
            while self.peek() != ")":
                args.append(self.read())
            self.take(")")
            return "app", f, tuple(args)
        if t.startswith(".") or t == "()":
            return "tag", t
        if t[0] == "x" and t[1:].isdigit():
            return "var", int(t[1:])
        if t[0].isalpha():
            return "ref", t
        raise Unsupported(f"unknown computational term: {t}")

    def expression(self):
        term = self.read()
        if self.pos != len(self.items):
            raise Unsupported("unread expression")
        return term


@lru_cache(maxsize=1 << 13)
def expression(text):
    """Read a definition. Most of them are in the book of every function."""
    return Reader(text).expression()


# The name of a term that binds one variable: the variable and the body.
FUNCTION = "function"


class Term:
    """A name with its arguments. Nothing may change a term.

    Equal terms are usually the same object, so comparing them is quick.
    """

    __slots__ = ("name", "args", "digest")
    known = {}

    def __new__(cls, name, args=()):
        # Terms share their arguments. Hashing each occurrence again would
        # take time exponential in the depth.
        digest = hash((name, args))
        term = cls.known.get(digest)
        if (term is not None and term.name == name and len(term.args) == len(args)
                and all(map(is_, term.args, args))):
            return term
        term = object.__new__(cls)
        term.name, term.args, term.digest = name, args, digest
        if len(cls.known) > 200_000:
            cls.known.clear()
        cls.known[digest] = term
        return term

    def __repr__(self):
        return f"Term(name={self.name!r}, args={self.args!r})"

    def __hash__(self):
        return self.digest

    def __eq__(self, other):
        """Compare each pair of shared parts once."""
        if self is other:
            return True
        if type(other) is not Term or self.digest != other.digest:
            return False
        seen, waiting = set(), [(self, other)]
        while waiting:
            a, b = waiting.pop()
            if a is b or (id(a), id(b)) in seen:
                continue
            if a.digest != b.digest or a.name != b.name or len(a.args) != len(b.args):
                return False
            seen.add((id(a), id(b)))
            if a.name == "#":
                if a.args != b.args:
                    return False
            else:
                waiting.extend(zip(a.args, b.args))
        return True

    def pretty(self):
        if self.name.startswith("$"):
            return self.name[1:]
        if self.name in ("Bool", "Nat"):
            return self.name
        if self.name == "#":
            return str(self.args[0]) + "n"
        if self.name == ".Succ":
            return "1n+" + self.args[0].pretty()
        ctor = self.name.startswith(".")
        name = self.name.removeprefix(".").replace("__", "_")
        for ns, short in [
            ("Semantics", "S"),
            ("Goose", "G"),
            ("Model", "M"),
            ("Bits", "B"),
            ("Signed", "Z"),
            ("Wasm", "W"),
            ("RowEdit", "E"),
        ]:
            name = name.replace(ns + "_3a_", short + ".")
        if name == FUNCTION:
            bound, body = self.args
            return f"+{bound.pretty()} => {body.pretty()}"
        args = ", ".join(a.pretty() for a in self.args)
        if ctor:
            return f"{name}{{{args}}}"
        if name.startswith("S.apply:"):
            return f"S.apply(~S.{name.split(':')[1]}, {args})"
        return name + "(" + args + ")"

    def brief(self, size=80):
        """The beginning of the text, for a message. The whole text repeats shared parts and can be endless."""
        left = size

        def cut(term):
            nonlocal left
            left -= 1
            if left < 0:
                return Term("$...")
            return term if not term.args or term.name == "#" else Term(term.name, tuple([cut(a) for a in term.args]))

        return cut(self).pretty()


@dataclass(slots=True)
class Closure:
    """A function that still waits for its next argument."""

    expr: tuple
    env: tuple


@dataclass(slots=True)
class Pair:
    first: object
    rest: object
    quoted: Term | None = None


@dataclass(slots=True)
class Suspension:
    expr: tuple
    env: tuple
    value: object = None


def wrap(tag, *args):
    v = "()"
    for k in reversed(args):
        v = Pair(k, v)
    return Pair("." + tag, v)


def natural(n):
    if n > 8191:
        raise Unsupported("large unary natural")
    v = wrap("Zero")
    for i in range(n):
        v = wrap("Succ", v)
    return v


def literal_mask(bits):
    """Recognize closed unions of 64-bit flags in the source expression."""
    if bits.name == "Bits_3a_unit64":
        bit = bits.args[0]
        if bit.name == "#" and bit.args[0] < 63:
            return 1 << bit.args[0]
    if bits.name == "Bits_3a_digits":
        width, value = bits.args
        if width == Term("#", (64,)) and value.name == "#":
            return value.args[0]
    if bits.name == "Bits_3a_expand" and bits.args[1] == Term("#", (64,)):
        groups = bits.args[0]
        word = 0
        shift = 0
        while groups.name == ".Con" and groups.args[0].name == "#" and shift < 63:
            word |= groups.args[0].args[0] << shift
            groups = groups.args[1]
            shift += 7
        return word if groups.name == ".Nil" else None
    if bits.name == "Bits_3a_union":
        a, b = map(literal_mask, bits.args)
        if a is not None and b is not None:
            return a | b
    return None


def expanded_mask(n):
    groups = Term(".Nil")
    for shift in reversed(range(0, n.bit_length(), 7)):
        groups = Term(".Con", (Term("#", (n >> shift & 127,)), groups))
    return Term("Bits_3a_expand", (groups, Term("#", (64,))))


class Neutral(Exception):
    """Pattern matching needs more information about an open argument."""


def variables(term):
    """Every variable in a term, also below a binder."""
    found, seen, waiting = set(), set(), [term]
    while waiting:
        term = waiting.pop()
        if term in seen:
            continue
        seen.add(term)
        if term.name.startswith("$"):
            found.add(term.name)
        elif term.name != "#":
            waiting.extend(term.args)
    return found


def binders(term):
    found, seen, waiting = set(), set(), [term]
    while waiting:
        term = waiting.pop()
        if term.name != "#" and term not in seen:
            seen.add(term)
            if term.name == FUNCTION:
                found.add(term.args[0].name)
            waiting.extend(term.args)
    return found


def rebuilt(term, change=None, stop=None):
    """Build a term again. Terms share their parts, so each different part is built once.

    `stop` gets a part before its arguments. It returns what stands there
    instead, or None to go on. `change` gets a part with its new arguments.
    """
    built = {}

    def build(term):
        # Equal parts are nearly always one object, and `term` keeps each alive.
        new = built.get(id(term))
        if new is None:
            new = stop(term) if stop else None
            if new is None and term.name == "#":
                # The literal can match, but its integer payload isn't a term.
                new = term
            if new is None:
                # A list keeps the stack of the interpreter itself shallow.
                args = [build(a) for a in term.args]
                new = term if all(map(is_, args, term.args)) else Term(term.name, tuple(args))
                new = change(new) if change else new
            built[id(term)] = new
        return new

    return build(term)


def substitute(term, before, after):
    def stop(part):
        if part is before or part == before:
            return after
        return part if part.name == FUNCTION and part.args[0] == before else None

    return after if term == before else rebuilt(term, stop=stop)


def named(term):
    """Name bound variables after the functions inside theirs, so that terms with the same meaning are equal."""
    heights = {}

    def change(part):
        inside = max((heights.get(a, 0) for a in part.args), default=0)
        if part.name == FUNCTION:
            own, body = part.args
            inside += 1
            name = Term(f"$bound{inside}", own.args)
            part = Term(FUNCTION, (name, substitute(body, own, name)))
        heights[part] = inside
        return part

    return rebuilt(term, change)


class Book:
    def __init__(self, text, budget=1):
        self.raw = dict(re.findall(r"^(\S+) : [^\n]* =\n  ([^\n]+)$", text, re.MULTILINE))
        # The name of the runner for calls with stack frames, once it is known.
        self.framed = None
        self.types = set(re.findall(r"^(\S+) : \*[^\n]* =$", text, re.MULTILINE))
        # Parse lazily. Neither proof terms nor dependent types need to
        # be interpreted. Stopping at an unknown input leaves an open call.
        self.functions = {}
        self.specialized = {}
        self.apply = {}
        # The open argument that stopped each call, and the functions
        # that a search leaves closed.
        self.blocked = {}
        self.opaque = set()
        self.depth = 0
        self.sequential = False
        self.fuel = self.nodes = 0
        self.allow(budget)
        for fn, body in self.raw.items():
            if fn.startswith("Semantics_3a_apply.qv"):
                op = re.search(r"\(Semantics_3a_(\w+) ", body)
                if op:
                    self.apply[fn] = "Semantics_3a_apply:" + op[1]

    def allow(self, budget=1):
        self.fuel += budget * 120_000
        self.nodes += budget * 700_000

    def force(self, item):
        if type(item) is Suspension:
            if item.value is None:
                item.value = self.evaluate(item.expr, item.env, [])
                item.expr = item.env = ()
            return item.value
        return item

    def data(self, value):
        value = self.force(value)
        if type(value) is Term:
            raise Neutral(value)
        return value

    def quote(self, value):
        """Reify a (possibly suspended) result as first-order syntax."""
        self.nodes -= 1
        if self.nodes < 0:
            raise Outgrown("term limit reached")
        value = self.force(value)
        if type(value) is Term:
            return value
        if type(value) is Closure:
            return self.function(value)
        if type(value) is not Pair:
            raise Unsupported(f"expected a data constructor, not {str(value)[:80]}")
        if value.quoted is None:
            value.quoted = self.constructor(value)
        return value.quoted

    def function(self, value):
        """Reify a continuation by running it on a variable of its own."""
        bound = Term(f"$h{self.depth}")
        self.depth += 1
        try:
            return Term(FUNCTION, (bound, self.quote(self.evaluate(value.expr, value.env, [bound]))))
        finally:
            self.depth -= 1

    def applied(self, function, argument):
        """Substitute the argument of a reified function."""
        bound, body = function.args
        argument = self.quote(argument)
        if variables(argument) & binders(body):
            raise Unsupported("a substitution would capture a variable")
        return self.unquote(substitute(body, bound, argument))

    def constructor(self, value):
        first = self.force(value.first)
        fields = self.force(value.rest)
        args = []
        while type(fields) is Pair:
            args.append(self.quote(fields.first))
            fields = self.force(fields.rest)
        if fields != "()" or type(first) != str:
            raise Unsupported("invalid tuple")
        if first == ".Zero":
            return Term("#", (0,))
        if first == ".Succ" and args[0].name == "#":
            return Term("#", (1 + args[0].args[0],))
        return Term(first, tuple(args))

    def unquote(self, term):
        """Reuse every unchanged subterm across the branches of a single proof."""
        if term not in self.specialized:
            self.specialized[term] = self.resume(term)
        return self.specialized[term]

    def resume(self, term):
        name = term.name
        if name.startswith("$"):
            return term
        if name == "#":
            return natural(term.args[0])
        if name == FUNCTION:
            bound, body = term.args
            return Term(FUNCTION, (bound, self.quote(self.unquote(body))))
        args = tuple([self.unquote(a) for a in term.args])
        if name.startswith("."):
            return wrap(name[1:], *args)
        if name.startswith("Semantics_3a_apply:"):
            name = next(key for key, val in self.apply.items() if val == name)
        return self.invoke(name, args)

    def wrap_call(self, fn, args):
        return Term(self.apply.get(fn, fn), tuple(self.quote(a) for a in args))

    def local_slot(self, locals_, index):
        """Walk closed local numbers without forcing values in skipped slots."""
        key = self.quote(index)
        if key.name != "#":
            return None
        # SetAt is the only constructor that supplies a value to Wasm.get.
        # Leave open or different constructors to ordinary reduction.
        for _ in range(256):
            row = self.force(locals_)
            if type(row) is not Pair or self.force(row.first) != ".Wasm_3a_SetAt":
                return None
            slot = self.data(row.rest)
            number = self.quote(slot.first)
            if number.name != "#":
                return None
            value = self.data(slot.rest)
            if key == number:
                return self.force(value.first)
            locals_ = self.data(value.rest).first
        return None

    def invoke(self, fn, args):
        self.fuel -= 1
        if self.fuel < 0:
            raise Outgrown("reduction limit")
        if fn in self.opaque:
            return self.wrap_call(fn, args)
        if fn not in self.raw:
            raise Unsupported(f"unknown function {fn}")
        # A suspended Bool.pick carries its result type as an erased
        # argument. Preserve the type name when reifying that choice.
        if fn in self.types and not args:
            return Term(fn)
        # A bind repeats its value in the continuation. While the value is
        # open, keep the call itself, which Bend unfolds to the same term.
        if self.sequential and fn in ("Semantics_3a_bind", "Semantics_3a_stage"):
            if type(self.force(args[-2])) is Term:
                return self.wrap_call(fn, args)
        if fn == "Wasm_3a_get":
            slot = self.local_slot(*args)
            if slot is not None:
                return slot
        if fn == "Bits_3a_at":
            # Inspect a compact literal in seven-bit groups, even when
            # its unsigned value is too large to expand as a natural.
            index, bits = map(self.quote, args)
            if (index.name == "#" and bits.name == "Bits_3a_expand"
                    and bits.args[1].name == "#"):
                groups, width = bits.args
                i = index.args[0]
                if i >= width.args[0]:
                    return wrap("False")
                while i >= 7 and groups.name == ".Con":
                    groups, i = groups.args[1], i - 7
                if groups.name == ".Nil":
                    return wrap("False")
                if groups.name == ".Con" and groups.args[0].name == "#":
                    return wrap("True" if groups.args[0].args[0] >> i & 1 else "False")
            return Term(fn, (index, bits))
        # Constant row strides often compile to shifts. Only normalize
        # small exponents, never an arbitrary machine word in unary.
        if fn == "Signed_3a_weight":
            arg = self.quote(args[0])
            if arg.name == "#" and arg.args[0] < 10:
                return natural(1 << arg.args[0])
        # A pair of small flag constants may already be a single mask
        # in the target. Leave open arguments in the original form.
        if fn == "Bits_3a_disjoin":
            expr = self.wrap_call(fn, args)
            width, left, right = expr.args
            if width in (Term("#", (32,)), Term("#", (64,))) and left.name == right.name == "#":
                mask = left.args[0] | right.args[0]
                if mask <= 8191:
                    return natural(mask)
            return expr
        # Treat constant folding as a candidate conversion. Bend must
        # still reduce each source OR to exactly the emitted payloads.
        if fn == "Bits_3a_union":
            bits = self.wrap_call(fn, args)
            mask = literal_mask(bits)
            return expanded_mask(mask) if mask is not None and mask > 8191 else bits
        # Compare closed magnitudes once. The small signed cases have
        # a clear sign bit. Treating 0 < 13 as unknown would introduce
        # an unreachable array access in the owner test.
        if fn in ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32"):
            a, b = map(self.quote, args)
            if a.name == b.name == "#" and (fn == "Nat.cmp" or max(a.args[0], b.args[0]) < 256):
                return wrap("LT" if a.args < b.args else "GT" if a.args > b.args else "EQ")
            if fn != "Nat.cmp":
                return Term(fn, (a, b))
        # A small nonnegative literal cannot be the -1 sentinel in
        # the signed division check. Bend recomputes both thresholds.
        if fn == "Semantics_3a_negative__equal":
            bits, value = map(self.quote, args)
            if bits == Term("#", (0,)) and value.name == "#" and value.args[0] < 256:
                return wrap("False")
            return Term(fn, (bits, value))
        # A series of guarded += updates can leave a closed sum on
        # each branch. Propose only small reductions. Bend rechecks
        # the safety test and the result against the original terms.
        if fn in ("Semantics_3a_safe", "Semantics_3a_sum"):
            expr = self.wrap_call(fn, args)
            width, left, right = expr.args[-3:]
            if left.name == right.name == "#" and left.args[0] + right.args[0] < 256:
                if fn == "Semantics_3a_safe" and width == Term("#", (63,)):
                    return wrap("True")
                if fn == "Semantics_3a_sum" and width == Term("#", (64,)):
                    return natural(left.args[0] + right.args[0])
            return expr
        # The offset of a word of a fixed layout, such as 3 * 8.
        if fn in ("Semantics_3a_multiply", "Semantics_3a_product__fits"):
            expr = self.wrap_call(fn, args)
            left, right = expr.args[-2:]
            if left.name == right.name == "#" and left.args[0] * right.args[0] < 256:
                if fn == "Semantics_3a_product__fits":
                    return wrap("True")
                if expr.args[0] == Term("#", (64,)):
                    return natural(left.args[0] * right.args[0])
            return expr
        # Leave bit arithmetic on open operands in its original form.
        if fn in (
            "Semantics_3a_trailing",
            "Semantics_3a_product__fits",
            "Semantics_3a_product__fits__at",
            "Semantics_3a_quotient",
            "Semantics_3a_endpoint__quotient",
            "Semantics_3a_rem__signed",
            "Semantics_3a_unsigned__result",
            "Semantics_3a_multiply",
            "Semantics_3a_factor",
            "Semantics_3a_bound__safe",
            "Semantics_3a_bound__result",
            "Semantics_3a_difference",
        ):
            return self.wrap_call(fn, args)
        # A small literal, such as the kind of a new row, has no sign bit
        # and fits every width. Its range tests have only one outcome.
        if fn in ("Signed_3a_high", "Bits_3a_extend"):
            expr = self.wrap_call(fn, args)
            if all(a.name == "#" for a in expr.args):
                value = expr.args[-1].args[0]
                if value < 1 << min(*(a.args[0] for a in expr.args[:-1]), 8):
                    return wrap("False") if fn == "Signed_3a_high" else natural(value)
            return expr
        # The bytes of a literal in a closed mask are closed as well.
        if fn == "Bits_3a_masked":
            expr = self.wrap_call(fn, args)
            if all(a.name == "#" for a in expr.args):
                width, a, b = (x.args[0] for x in expr.args)
                return natural(a & b & ((1 << width) - 1))
            return expr
        # A stored small constant already has the width of its field.
        if fn == "Bits_3a_low":
            width, value = map(self.quote, args)
            if width.name == value.name == "#" and value.args[0] < min(256, 1 << min(width.args[0], 8)):
                return natural(value.args[0])
            return Term(fn, (width, value))
        if fn.startswith(("Bits_3a_", "Signed_3a_")):
            return self.wrap_call(fn, args)
        if fn not in self.functions:
            if fn == "List":
                # A type that a generic function takes. Nothing looks into it.
                kind = str(self.force(args[0])).removeprefix(".Q")
                return Term(f"$List<&{kind},{self.quote(args[1]).pretty()}>")
            try:
                self.functions[fn] = expression(self.raw[fn])
            except (Unsupported, IndexError) as exc:
                raise Unsupported(f"{fn}: {exc}") from exc
        try:
            return self.evaluate(self.functions[fn], (), list(reversed(args)))
        except Neutral as stop:
            call = self.wrap_call(fn, args)
            self.blocked[call] = stop.args[0]
            return call

    def evaluate(self, expr, env, stack):
        # Applications push arguments without forcing them. Force only
        # at a match, to inspect a value or to report an open expression.
        while True:
            op = expr[0]
            if op == "app":
                stack += [env[x[1]] if x[0] == "var" else Suspension(x, env) for x in reversed(expr[2])]
                expr = expr[1]
            elif op == "ref":
                return self.invoke(expr[1], tuple(reversed(stack)))
            elif op == "var":
                v = env[expr[1]]
                if not stack:
                    return self.force(v)
                if type(v) is Suspension and v.expr:
                    expr, env = v.expr, v.env
                    continue
                v = self.force(v)
                if type(v) is Closure:
                    expr, env = v.expr, v.env
                elif type(v) is Term and v.name == FUNCTION and stack:
                    # A quoted function takes its arguments one at a time.
                    expr, env = ("var", 0), (self.applied(v, stack.pop()),)
                else:
                    raise Unsupported("not a function")
            elif op == "tag":
                return expr[1]
            elif op == "pair":
                first, rest = expr[1:]
                return Pair(first[1] if first[0] == "tag" else Suspension(first, env),
                            rest[1] if rest[0] == "tag" else Suspension(rest, env))
            elif not stack and op in ("bind", "pair_match", "test"):
                return Closure(expr, env)
            elif op == "let" or op == "bind":
                if expr[1] != len(env):
                    raise Unsupported(f"non-sequential scope {expr[1]}/{len(env)}")
                x = Suspension(expr[2], env) if op == "let" else stack.pop()
                env = env + (x,)
                expr = expr[-1]
            elif op == "pair_match":
                pair = self.data(stack.pop())
                if type(pair) is not Pair:
                    raise Unsupported(f"expected pair: {str(pair)[:600]}")
                stack.extend((pair.rest, pair.first))
                expr = expr[1]
            elif op == "test":
                label = self.data(stack[-1])
                if label == expr[1]:
                    stack.pop()
                    expr = expr[2]
                else:
                    expr = expr[3]
            else:
                raise Unsupported("empty match")
