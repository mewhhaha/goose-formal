"""Check the type of every expression in the function bodies.

The body comparison shows that the checked tree has the shape of the
source. Here each node's type must follow from its operands, the declared
types and the place where the value goes. Values may change type only
through the conversions in `Types.converts`.
"""
import operator
from collections import Counter

from .capture import TYPES, chain, row
from .frontend import require

VOID, BOOL, I32, I64, U8, U64, F64 = 0, 1, 4, 5, 6, 9, 11
CONST, OPTIONAL = 4, 2
FIXED, GROWING = 0, 3
VAR, GENERIC, UNSIGNED, IMPLICIT, MULTI = (1 << b for b in (0, 7, 9, 11, 23))
SCALARS = {spelling: ty for ty, (spelling, *_) in TYPES.items() if 1 <= ty <= 11}
STATEMENTS = {28, 29, 30, 33, 34, 35, 36}
COMPARE = {37, 38, 39, 40, 41, 42}
ARITHMETIC = {21, 22, 23, 24, 25}
BITS = {49, 50, 51}
SHIFTS = {43, 44}
LOGIC = {52, 53}
# Assignment operators and the binary operators that they stand for.
UPDATES = {26: 21, 27: 22, 28: 23, 29: 24, 30: 25, 31: 49, 32: 50, 33: 51, 34: 21, 35: 22, 45: 43, 46: 44}
# Division of literals is refused, because it may count as a literal or not.
FOLDED = {21: operator.add, 22: operator.sub, 23: operator.mul, 43: operator.lshift, 44: operator.rshift,
          49: operator.and_, 50: operator.or_, 51: operator.xor}


class Types:
    def __init__(self, audit):
        self.audit = audit
        self.nodes = audit.nodes
        self.types = audit.types
        self.symbols = audit.symbols
        self.counts = Counter()
        self.constants = {}
        self.arguments = {}
        self.copies = {}
        self.pending = set()
        self.natural = {}
        self.broken = {n["symbol"] for n in audit.nodes if n["kind"] == 34}
        # Every declaration that a call could name, without copies.
        self.declared_as = {}
        for n in audit.nodes:
            if n["kind"] == 3 and n["origin"] == -1:
                self.declared_as.setdefault(self.text(n), []).append(n)
        # Names that some path may show to be non-null.
        self.tested = set()
        for n in audit.nodes:
            if n["kind"] == 19 and n["integer"] in (37, 38):
                a, b = (audit.nodes[n[k]] for k in ("left", "right"))
                self.tested |= {x["symbol"] for x, y in ((a, b), (b, a)) if x["kind"] == 17 and y["kind"] == 16}

    # Types

    def kind(self, ty):
        return row(self.types, ty)["kind"]

    def integer(self, ty):
        return 2 <= ty <= 9

    def number(self, ty):
        return 2 <= ty <= 11

    def same(self, a, b):
        """The checker has two entries for const u8[:]."""
        keys = "kind", "element", "flags", "storage", "size"
        a, b = row(self.types, a), row(self.types, b)
        return a == b or a["kind"] == b["kind"] == 6 and all(a[k] == b[k] for k in keys)

    def bounds(self, ty):
        bits = row(self.types, ty)["count"]
        return (0, (1 << bits) - 1) if ty >= 6 else (-(1 << bits - 1), (1 << bits - 1) - 1)

    def base(self, ty):
        """The type behind a reference."""
        t = row(self.types, ty)
        require(t["kind"] != 7 or not t["flags"] & OPTIONAL, "use of an optional reference")
        return t["element"] if t["kind"] == 7 else ty

    def list(self, head):
        return list(chain(self.nodes, head))

    def value(self, n):
        """The value of a constant integer expression, or None."""
        kind = n["kind"]
        if kind == 12:
            return n["integer"] % (1 << 64) if n["flags"] & UNSIGNED else n["integer"]
        if kind == 17 and n["symbol"] != -1:
            return self.constant(row(self.symbols, n["symbol"])["node"])
        if kind == 18 and n["integer"] in (22, 48):
            value = self.value(row(self.nodes, n["left"]))
            return None if value is None else -value if n["integer"] == 22 else ~value
        if kind == 19 and n["integer"] in FOLDED:
            a, b = (self.value(row(self.nodes, n[k])) for k in ("left", "right"))
            if a is None or b is None or n["integer"] in SHIFTS and not 0 <= b < 64:
                return None
            value = FOLDED[n["integer"]](a, b)
            low, high = self.bounds(n["type_id"])
            return value if low <= value <= high else None
        return None

    def constant(self, i):
        """An immutable variable with a constant initializer."""
        if i not in self.constants:
            self.constants[i] = None
            n = self.nodes[i] if i != -1 else None
            fixed = n and n["kind"] == 10 and not n["flags"] & (VAR | MULTI)
            if fixed and n["right"] != -1 and self.integer(n["type_id"]):
                self.constants[i] = self.value(row(self.nodes, n["right"]))
        return self.constants[i]

    # Written types

    def written(self, n):
        """Resolve a written type and compare it with the node's type."""
        ty = row(self.types, n["type_id"])
        name = self.text(n)
        if n["kind"] == 38:
            if name in self.arguments:
                expected = self.arguments[name] = self.arguments[name] or ty["id"]
            elif name in SCALARS:
                expected = SCALARS[name]
            else:
                require(name in self.audit.records, f"unknown type {name}")
                expected = self.audit.records[name]["type_id"]
            require(ty["id"] == expected, f"wrong type {name}")
            return expected
        element = self.written(row(self.nodes, n["left"]))
        require(ty["element"] == element and ty["storage"] == 0 and ty["flags"] == n["flags"] & (CONST | OPTIONAL),
                "wrong written type")
        if n["kind"] == 40:
            require(ty["kind"] == 7, "wrong written type")
        elif n["integer"] == 5:
            require(ty["kind"] == 6, "wrong written type")
        else:
            size = -1 if n["integer"] == GROWING else self.value(row(self.nodes, n["right"]))
            require((ty["kind"], ty["array_kind"], ty["count"]) == (5, n["integer"], size), "wrong written type")
        return ty["id"]

    def text(self, n):
        return row(self.audit.tokens, n["token"])["text"]

    def signature(self, decl):
        """Read the type arguments of a copy off its parameters and results."""
        if decl["id"] not in self.copies:
            template = row(self.nodes, decl["origin"])
            names = [self.text(n) for n in self.list(template["third"])]
            self.arguments = dict.fromkeys(names)
            for param in self.list(decl["first"]):
                ty = self.written(row(self.nodes, param["left"]))
                if not self.same(ty, param["type_id"]):
                    # A copy may take a borrow as const. Its body is checked
                    # with that type.
                    t, actual = row(self.types, ty), row(self.types, param["type_id"])
                    require(t["kind"] in (6, 7) and t["kind"] == actual["kind"] and t["element"] == actual["element"]
                            and t["flags"] | CONST == actual["flags"], "wrong type of a parameter")
                    self.counts["const_parameters"] += 1
                self.declared(param, param["type_id"])
            ty = row(self.types, decl["type_id"])
            results = [self.written(n) for n in self.list(decl["left"])]
            require(ty["kind"] == 10 and results == ([] if ty["element"] == VOID else self.results(ty["element"])),
                    "wrong result of a copy")
            self.copies[decl["id"]] = self.arguments
        return self.copies[decl["id"]]

    def body(self, i):
        decl = row(self.nodes, i)
        copy = i not in self.audit.functions
        self.arguments = dict(self.signature(decl)) if copy else {}
        require(row(self.types, decl["type_id"])["element"] == VOID or self.leaves(row(self.nodes, decl["right"])),
                "function without a result")
        self.check(row(self.nodes, decl["right"]))
        if copy:
            require(None not in self.arguments.values(), "unknown type argument")
            self.copies[i] = self.arguments

    def generated(self, i):
        """The comparison helper has no written parameter types."""
        decl = row(self.nodes, i)
        self.arguments = {}
        for param in self.list(decl["first"]):
            self.declared(param, param["type_id"])
            view = row(self.types, param["type_id"])
            require(view["kind"] == 6 and view["element"] == U8, "wrong type of a parameter")
        require(row(self.types, decl["type_id"])["element"] == BOOL, "wrong result of a comparison")
        self.check(row(self.nodes, decl["right"]))

    # Conversions

    def converts(self, n, target):
        """How the value of n becomes a value of the target type, or None."""
        source = n["type_id"]
        if source in (VOID, -1):
            return None
        if self.same(source, target):
            return "same"
        s, t = row(self.types, source), row(self.types, target)
        if n["kind"] == 27 and n["third"] != -1:
            arms = [self.tail(n[k]) for k in ("right", "third")]
            ways = [self.converts(x, target) for x in arms if not self.leaves(x)]
            return None if None in ways else "branches"
        if self.integer(source) and self.integer(target):
            least, most = self.bounds(target)
            if self.holds(target, source):
                return "widened"
            value = self.value(n) if self.literal(n) else None
            return "constant" if value is not None and least <= value <= most else None
        if self.integer(source) and target in (10, 11):
            return "integer_to_float"
        if n["kind"] == 16:
            return "null" if t["kind"] == 7 and t["flags"] & OPTIONAL else None
        same = s["element"] == t["element"] and not s["flags"] & CONST & ~t["flags"]
        if t["kind"] == 6 and s["kind"] in (5, 6) and same and s["storage"] == t["storage"] == 0:
            if s["kind"] == 5 and not t["flags"] & CONST and not self.writable(n):
                return None
            return "slice"
        if t["kind"] == s["kind"] == 7 and same and s["flags"] & ~t["flags"] == 0:
            return "reference"
        return None

    def tail(self, i):
        """The value of a branch. A void block has none, even if its last
        statement does."""
        n = row(self.nodes, i)
        if n["kind"] == 11 and n["type_id"] not in (VOID, -1):
            *_, n = chain(self.nodes, n["first"])
            return self.tail(n["id"]) if n["kind"] == 11 else n
        return n

    def goes(self, i, target, what):
        """Check a value and its conversion to the type of its destination."""
        n = row(self.nodes, i)
        self.check(n, target)
        if self.leaves(n):
            return
        way = self.converts(n, target)
        require(way, f"{what} {n['id']} of type {n['type_id']} does not fit type {target}")
        self.counts["conversion_" + way] += way != "same"

    def writable(self, n, rebound=False):
        """Whether a place may be changed through this expression.

        An immutable variable cannot be assigned as a whole. Its fields and
        elements stay writable, as in the pinned compiler.
        """
        kind = n["kind"]
        if kind == 17:
            decl = row(self.nodes, row(self.symbols, n["symbol"])["node"])
            whole = rebound or self.number(n["type_id"]) or n["type_id"] == BOOL
            return not whole or decl["kind"] == 10 and bool(decl["flags"] & VAR)
        if kind == 18 and n["integer"] == 23:
            return not row(self.types, row(self.nodes, n["left"])["type_id"])["flags"] & CONST
        if kind in (21, 22):
            base = row(self.nodes, n["left"])
            ty = row(self.types, base["type_id"])
            return not ty["flags"] & CONST if kind == 22 and ty["kind"] == 6 else self.writable(base)
        # Other expressions are new values.
        return kind != 18

    def leaves(self, n):
        """Whether control never reaches the end of a node."""
        if n["kind"] in (33, 34, 35):
            return not n["flags"] & IMPLICIT
        if n["kind"] == 11:
            items = self.list(n["first"])
            return bool(items) and self.leaves(items[-1])
        if n["kind"] == 27 and n["third"] != -1:
            return all(self.leaves(row(self.nodes, n[k])) for k in ("right", "third"))
        if n["kind"] == 20 and n["symbol"] != -1:
            return row(self.symbols, n["symbol"])["flags"] == 65 and self.text(row(self.nodes, n["left"])) == "exit"
        return n["kind"] == 30 and n["id"] not in self.broken

    # Expressions

    def check(self, n, expected=None):
        self.counts["typed"] += 1
        require(n["coerced_type"] == -1, "unexpected coercion")
        if n["kind"] in STATEMENTS:
            require(n["type_id"] == VOID, f"statement {n['id']} with a value")
        method = getattr(self, f"kind_{n['kind']}", None)
        require(method, f"no type rule for kind {n['kind']}")
        try:
            method(n, expected)
        except ValueError as exc:
            if "node" in str(exc):
                raise
            raise ValueError(f"{exc} at node {n['id']}") from exc

    def left(self, n, expected=None):
        child = row(self.nodes, n["left"])
        self.check(child, expected)
        return child["type_id"]

    def right(self, n, expected=None):
        child = row(self.nodes, n["right"])
        self.check(child, expected)
        return child["type_id"]

    def kind_12(self, n, expected):
        # A literal is an i64 or takes the type that its place asks for.
        ty = n["type_id"]
        want = I64 if expected is None else expected
        natural = U64 if n["flags"] & UNSIGNED else I64
        require(ty == natural or ty == want and self.integer(ty), "wrong type of a literal")
        low, high = self.bounds(ty)
        require(low <= self.value(n) <= high, "literal out of range")

    def kind_13(self, n, expected):
        require(n["type_id"] == F64 or n["type_id"] == expected == 10, "wrong type of a floating literal")

    def kind_14(self, n, _):
        ty = row(self.types, n["type_id"])
        require(ty["kind"] == 6 and ty["element"] == U8 and ty["flags"] == CONST, "wrong type of a string")

    def kind_15(self, n, _):
        require(n["type_id"] == BOOL, "wrong type of a Boolean")

    def kind_16(self, n, expected):
        ty = row(self.types, n["type_id"])
        require(ty["kind"] == 7 and ty["flags"] & OPTIONAL and (n["type_id"] == expected or ty["element"] == VOID),
                "wrong type of null")

    def kind_17(self, n, _):
        symbol = row(self.symbols, n["symbol"])
        ty, declared = row(self.types, n["type_id"]), row(self.types, symbol["type_id"])
        require(not symbol["flags"] & 1, "function used as a value")
        if ty != declared:
            # The path check of trusted/presence.py covers these uses.
            require(ty["kind"] == declared["kind"] == 7 and ty["element"] == declared["element"]
                    and ty["flags"] | OPTIONAL == declared["flags"], "wrong type of a name")
            self.counts["narrowed"] += 1

    def kind_18(self, n, expected):
        op, ty = n["integer"], n["type_id"]
        if op == 23:
            inner = row(self.types, self.left(n))
            require(inner["kind"] == 7 and inner["element"] == ty and not inner["flags"] & OPTIONAL,
                    "wrong dereference")
        elif op == 49:
            outer = row(self.types, ty)
            require(outer["kind"] == 7 and self.left(n) == outer["element"]
                    and (outer["flags"] & CONST or self.writable(row(self.nodes, n["left"]))), "wrong reference")
        elif op == 47:
            require(self.left(n) == ty == BOOL, "wrong negation")
        else:
            # Only signed integers and floats have a negation, only integers a complement.
            allowed = ty < U8 or ty > U64 if op == 22 else self.integer(ty)
            wanted = expected if op == 48 and self.flexible(n) else None
            require(op in (22, 48) and self.left(n, wanted) == ty and self.number(ty) and allowed,
                    "wrong unary operand")

    # Types without a destination
    #
    # The type of an operator depends on the operands and not on the place
    # where its result goes. Only literals, and operators and conditionals
    # that hold nothing else, take the type that their place asks for. Where
    # the compiler's choice depends on more than that, the rules refuse the
    # program, because they could accept a wrong type as well.

    def literal(self, n):
        """Whether an expression consists of integer literals."""
        kind = n["kind"]
        if kind in (18, 19) and n["integer"] in (22, 48, *FOLDED):
            return all(self.literal(row(self.nodes, n[k])) for k in ("left", "right") if n[k] != -1)
        return kind == 12

    def flexible(self, n):
        """Whether an expression takes the integer type that its place asks for."""
        n = self.tail(n["id"])
        kind, op = n["kind"], n["integer"]
        if self.literal(n):
            return True
        if kind == 27:
            arms = self.arms(n)
            return bool(arms) and all(map(self.flexible, arms))
        if kind == 18 and op == 48 or kind == 19 and op in SHIFTS:
            return self.flexible(row(self.nodes, n["left"]))
        return kind == 19 and op in ARITHMETIC | BITS and all(
            self.flexible(row(self.nodes, n[k])) for k in ("left", "right"))

    def arms(self, n):
        """The values that a conditional may have."""
        arms = [row(self.nodes, n[k]) for k in ("right", "third") if n[k] != -1]
        return [self.tail(a["id"]) for a in arms if not self.leaves(a)]

    def own(self, n):
        """The type of a value whose place asks for none, computed from its parts."""
        n = self.tail(n["id"])
        if n["id"] not in self.natural:
            self.natural[n["id"]] = self.compute(n)
        return self.natural[n["id"]]

    def compute(self, n):
        kind, op = n["kind"], n["integer"]
        require(kind not in (24, 25), "unsupported place of an array")
        if kind == 12:
            return U64 if n["flags"] & UNSIGNED else I64
        if kind == 13:
            return F64
        if kind == 18 and op in (22, 48) or kind == 19 and op in SHIFTS:
            return self.own(row(self.nodes, n["left"]))
        if kind == 19 and op in ARITHMETIC | BITS:
            require(op in FOLDED or not all(self.literal(row(self.nodes, n[k])) for k in ("left", "right")),
                    "unsupported division of literals")
            return self.common([row(self.nodes, n[k]) for k in ("left", "right")], self.flexible)
        if kind == 27:
            arms = self.arms(n)
            if arms and all(self.number(a["type_id"]) for a in arms):
                require(self.alike(arms), "unsupported branches of a conditional")
                return self.common(arms, self.flexible)
            types = {a["type_id"] for a in arms}
            return types.pop() if len(types) == 1 else n["type_id"]
        return n["type_id"]

    def common(self, values, skip):
        """The widest type of the values. Flexible ones do not count beside others."""
        fixed = [n for n in values if not skip(n)]
        types = {self.own(n) for n in fixed or values}
        wide = [a for a in types if all(self.holds(a, b) for b in types)]
        require(len(wide) == 1, "values without a common type")
        [ty] = wide
        # A named constant may adapt like a literal, or not.
        require(len(types) == 1 or not any(map(self.named, fixed)), "unsupported use of a named constant")
        for n in values:
            if fixed and skip(n) and self.literal(n) and self.integer(ty):
                low, high = self.bounds(ty)
                value = self.value(n)
                require(value is not None and low <= value <= high, "literal beside a narrower type")
        return ty

    def alike(self, values):
        """Whether no shift of a literal stands beside a value of another type."""
        fixed = {self.own(n) for n in values if not self.flexible(n)}
        shifts = {self.own(n) for n in values if self.flexible(n) and not self.literal(n)}
        return not (fixed and shifts) or fixed == shifts

    def named(self, n):
        """Whether a value is computed from literals and constants without a written type."""
        n = self.tail(n["id"])
        if n["kind"] == 17:
            decl = row(self.nodes, row(self.symbols, n["symbol"])["node"])
            return self.value(n) is not None and decl["left"] == -1
        if n["kind"] == 19 and n["integer"] in SHIFTS:
            return self.named(row(self.nodes, n["left"]))
        if n["kind"] == 27:
            return any(map(self.named, self.arms(n)))
        parts = [row(self.nodes, n[k]) for k in ("left", "right") if n[k] != -1]
        return n["kind"] in (18, 19) and all(self.named(p) or self.literal(p) for p in parts) and not self.literal(n)

    def holds(self, wide, narrow):
        """Whether each value of one numeric type has the same value in another."""
        if wide == narrow or wide in (10, F64) and self.integer(narrow):
            return True
        if not (self.integer(wide) and self.integer(narrow)):
            return False
        low, high = self.bounds(narrow)
        least, most = self.bounds(wide)
        return least <= low and high <= most

    def settled(self, n, wanted):
        """Compare the type of a computed value with its own or the wanted one."""
        numeric = wanted is not None and self.integer(wanted)
        own = self.own(n)
        if numeric and self.flexible(n) and not self.literal(n):
            own = wanted
        require(n["type_id"] == own, f"type {n['type_id']} where type {own} follows from the parts")

    def fixed_arms(self, n):
        """Whether a place may widen a conditional without changing its arms."""
        n = self.tail(n["id"])
        if n["kind"] == 27:
            return all(map(self.fixed_arms, self.arms(n)))
        return self.literal(n) or not self.flexible(n)

    def operands(self, n, expected=None):
        """A flexible operand takes the type of the other one."""
        left, right = row(self.nodes, n["left"]), row(self.nodes, n["right"])
        if self.flexible(left) and self.flexible(right):
            self.check(left, expected)
            self.check(right, expected)
            return left, right
        for one, other in ((left, right), (right, left)):
            wanted = None if self.flexible(other) else self.own(other)
            widened = wanted is not None and self.number(self.own(one)) and self.number(wanted)
            if not self.flexible(one) and not (widened and self.fixed_arms(one)
                                               and self.holds(wanted, self.own(one))):
                wanted = None
            self.check(one, wanted)
        return left, right

    def kind_19(self, n, expected):
        op, ty = n["integer"], n["type_id"]
        if op in LOGIC:
            require(self.left(n) == self.right(n) == ty == BOOL, "wrong operands of a connective")
            return
        if op in SHIFTS:
            wanted = expected if self.flexible(n) and not self.literal(n) else None
            count = row(self.nodes, n["right"])
            # A named count may decide the type of a shifted literal.
            require(not self.flexible(n) or not self.named(count), "unsupported use of a named constant")
            require(self.integer(ty) and self.left(n, wanted) == ty
                    and self.integer(self.right(n, ty if self.literal(count) else None)), "wrong operands of a shift")
            self.settled(n, expected)
            return
        left, right = self.operands(n, None if op in COMPARE or self.literal(n) else expected)
        a, b = left["type_id"], right["type_id"]
        if op in COMPARE:
            require(ty == BOOL, "comparison without a Boolean result")
            if op in (37, 38) and 7 in (self.kind(a), self.kind(b)):
                a, b = row(self.types, a), row(self.types, b)
                require(16 in (left["kind"], right["kind"]) and a["kind"] == b["kind"] == 7
                        and a["flags"] & b["flags"] & OPTIONAL, "wrong reference comparison")
                return
            ok = self.number(a) and self.number(b) or op in (37, 38) and a == b == BOOL
            require(ok and (self.converts(left, b) or self.converts(right, a)), "wrong operands of a comparison")
            return
        self.settled(n, expected)
        require(self.number(ty) and (op in ARITHMETIC or op in BITS and self.integer(ty))
                and self.converts(left, ty) and self.converts(right, ty), "wrong operands of an operator")

    def kind_20(self, n, _):
        symbol = row(self.symbols, n["symbol"])
        args = self.list(n["first"])
        require(row(self.nodes, n["left"])["type_id"] == -1, "typed function name")
        if symbol["node"] == -1:
            require(symbol["flags"] == 65, "call without a declaration")
            name = self.audit.tokens[row(self.nodes, n["left"])["token"]]["text"]
            rule = getattr(self, "builtin_" + name, None)
            require(rule, f"no type rule for builtin {name}")
            rule(n, args)
            self.counts["builtin_calls"] += 1
            return
        decl = row(self.nodes, symbol["node"])
        signature = row(self.types, decl["type_id"])
        params = self.list(decl["first"])
        self.chosen(n, decl, args)
        given = self.list(row(self.nodes, n["left"])["first"])
        if given:
            types, here = [self.written(ty) for ty in given], self.arguments
            wanted = self.signature(decl)
            self.arguments = here
            require(len(types) == len(wanted) and all(a == b for a, b in zip(types, wanted.values())),
                    "wrong type arguments")
        require(symbol["flags"] in (1, 33) and signature["kind"] == 10 and signature["declaration"] == decl["id"]
                and signature["element"] == n["type_id"] and len(params) == len(args), "wrong call signature")
        for param, arg in zip(params, args):
            self.goes(arg["id"], param["type_id"], "argument")

    def chosen(self, n, decl, args):
        """The named declaration must be the only one that fits, or fit best."""
        name = self.text(row(self.nodes, n["left"]))
        require(self.text(decl) == name, f"call of {name} goes to another function")
        if name.startswith("__goose_"):
            self.pending.add(decl["id"])
            return
        given = row(self.nodes, n["left"])["first"] != -1
        origin = decl["origin"] if decl["origin"] != -1 else decl["id"]
        others = [d for d in self.declared_as[name] if d["id"] != origin]
        if not others and decl["origin"] == -1:
            # Nothing to choose. The arguments are checked with the call.
            return
        args = args[:self.audit.written.get(n["id"], len(args))]
        found = self.fit(row(self.nodes, origin), args, given)
        require(found, f"arguments of {name} do not fit")
        for other in others:
            score = self.fit(other, args, given)
            require(score is None or found[0] == len(args) > score[0], f"ambiguous call of {name}")
        if decl["origin"] == -1:
            return
        here = self.arguments
        wanted = self.signature(decl)
        self.arguments = here
        if not given:
            # A parameter that only a literal gives its type has special rules.
            require(all(found[2].values()), f"unsupported type argument of {name}")
            require(found[1] == wanted, f"call of the wrong copy of {name}")
        for param, source, arg in zip(self.list(decl["first"]), self.list(row(self.nodes, origin)["first"]), args):
            if param["type_id"] != source["type_id"] and not wanted:
                require(row(self.types, arg["type_id"])["flags"] & CONST or not self.writable(arg),
                        f"needless const copy of {name}")

    def fit(self, decl, args, given):
        """Match arguments with written parameters.

        Returns how many match exactly and the type arguments, or None.
        """
        params = self.list(decl["first"])
        if len(params) < len(args) or any(p["right"] == -1 for p in params[len(args):]):
            return None
        names = [self.text(n) for n in self.list(decl["third"])]
        found, weak, exact = dict.fromkeys(names), {}, 0
        for param, arg in zip(params, args):
            source = row(self.nodes, param["left"])
            ty = self.own(arg)
            if ty == -1:
                return None
            layers = []
            while source["kind"] != 38:
                layers.append(source)
                source = row(self.nodes, source["left"])
            for layer in layers:
                t = row(self.types, ty)
                if t["kind"] == 7:
                    ty = t["element"]
                    t = row(self.types, ty)
                if layer["kind"] == 39:
                    if t["kind"] not in (5, 6) or layer["integer"] == GROWING and t["array_kind"] != GROWING:
                        return None
                    ty = t["element"]
            name = self.text(source)
            if name in found:
                (weak if self.flexible(arg) else found).setdefault(name, ty)
                if not self.flexible(arg):
                    found[name] = found[name] or ty
            elif name in SCALARS:
                if layers and SCALARS[name] != ty or not layers and not self.number(ty) and SCALARS[name] != ty:
                    return None
                exact += SCALARS[name] == ty
            else:
                t = row(self.types, ty)
                if t["kind"] != 8 or self.text(row(self.nodes, t["declaration"])) != name:
                    return None
                exact += 1
        strong = dict(found)
        for name in names:
            found[name] = found[name] or weak.get(name)
        # A type argument that no parameter mentions must be written.
        return None if None in found.values() and not given else (exact, found, strong)

    def receiver(self, n, args, count, growing=True):
        """The array that a builtin works on. Mutation needs an exclusive one."""
        require(len(args) in count, "wrong number of arguments of a builtin")
        self.check(args[0])
        given = row(self.types, args[0]["type_id"])
        array = row(self.types, self.base(given["id"]))
        require(array["kind"] in (5, 6) and (not growing or array["kind"] == 5 and array["array_kind"] == GROWING
                                             and not given["flags"] & CONST
                                             and (given["kind"] == 7 or self.writable(args[0]))),
                "wrong receiver of a builtin")
        return array

    def builtin_len(self, n, args):
        self.receiver(n, args, {1}, growing=False)
        require(n["type_id"] == I64, "wrong type of a length")

    def builtin_push(self, n, args):
        array = self.receiver(n, args, {2})
        self.goes(args[1]["id"], array["element"], "pushed value")
        result = row(self.types, n["type_id"])
        require(result["kind"] == 7 and result["element"] == array["element"] and not result["flags"],
                "wrong result of a push")

    def builtin_append(self, n, args):
        array = self.receiver(n, args, {2})
        self.check(args[1])
        source = row(self.types, self.base(args[1]["type_id"]))
        require(n["type_id"] == VOID and source["kind"] in (5, 6) and source["element"] == array["element"],
                "wrong appended value")

    def builtin_clear(self, n, args):
        self.receiver(n, args, {1})
        require(n["type_id"] == VOID, "wrong type of a builtin")

    def builtin_resize(self, n, args):
        array = self.receiver(n, args, {2, 3})
        self.goes(args[1]["id"], I64, "length")
        if len(args) == 3:
            self.goes(args[2]["id"], array["element"], "fill")
        require(n["type_id"] == VOID, "wrong type of a builtin")

    def builtin_pop(self, n, args):
        require(self.receiver(n, args, {1})["element"] == n["type_id"], "wrong type of a builtin")

    def builtin_pop_n(self, n, args):
        self.receiver(n, args, {2})
        self.goes(args[1]["id"], I64, "count")
        require(n["type_id"] == VOID, "wrong type of a builtin")

    def builtin_format(self, n, args):
        """Appends numbers and text to an array of bytes."""
        require(self.receiver(n, args, range(2, 100))["element"] == U8 and n["type_id"] == VOID, "wrong format")
        for arg in args[1:]:
            self.check(arg)
            ty = row(self.types, self.base(arg["type_id"]))
            require(self.number(ty["id"]) or ty["id"] == BOOL or ty["kind"] in (5, 6) and ty["element"] == U8,
                    "wrong formatted value")

    def builtin_bytes_of(self, n, args):
        self.receiver(n, args, {1}, growing=False)
        require(n["type_id"] == 12, "wrong type of a builtin")

    def builtin_from_bytes(self, n, args):
        require(self.receiver(n, args, {1}, growing=False)["element"] == U8, "wrong bytes")
        [written] = self.list(row(self.nodes, n["left"])["first"])
        require(self.results(n["type_id"]) == [self.written(written), BOOL], "wrong type of a builtin")

    def builtin_move_from(self, n, args):
        a = self.receiver(n, args, {2}, growing=False)
        self.check(args[1])
        require(args[0]["type_id"] == args[1]["type_id"] and a["kind"] == 6 and not a["flags"] & CONST
                and n["type_id"] == VOID, "wrong move")

    def builtin_hardware_threads(self, n, args):
        require(not args and n["type_id"] == I64, "wrong type of a builtin")

    def builtin_exit(self, n, args):
        [status] = args
        self.goes(status["id"], I64, "status")
        require(n["type_id"] == VOID, "wrong type of a builtin")

    def builtin_assert(self, n, args):
        [test] = args
        self.check(test)
        require(test["type_id"] == BOOL and n["type_id"] == VOID, "wrong assertion")

    def kind_21(self, n, _):
        record = row(self.types, self.left(n))
        field = row(self.nodes, n["symbol"])
        require(record["kind"] == 8 and field["type_id"] == n["type_id"]
                and field["id"] in self.fields(record), "wrong member")

    def fields(self, record):
        return {f["id"]: f for f in self.list(row(self.nodes, record["declaration"])["first"])}

    def kind_22(self, n, _):
        array = row(self.types, self.left(n))
        require(array["kind"] in (5, 6) and array["element"] == n["type_id"]
                and self.integer(self.right(n)), "wrong index")

    def kind_23(self, n, _):
        array, ty = row(self.types, self.left(n)), row(self.types, n["type_id"])
        require(ty["kind"] == 6 and array["kind"] in (5, 6) and ty["element"] == array["element"]
                and not array["flags"] & CONST & ~ty["flags"]
                and (array["kind"] == 6 or ty["flags"] & CONST or self.writable(row(self.nodes, n["left"]))),
                "wrong slice")
        for bound in (n["right"], n["third"]):
            if bound != -1:
                self.goes(bound, I64, "slice bound")

    def elements(self, n, items, expected):
        ty = row(self.types, n["type_id"])
        require(ty["kind"] == 5, "wrong type of an array")
        wanted = row(self.types, expected) if expected is not None else None
        if not (wanted and wanted["kind"] in (5, 6) and wanted["element"] == ty["element"]):
            first = items[0] if items else None
            require(first and (not self.literal(first) or all(map(self.literal, items))),
                    "unsupported elements of an array")
            require(ty["element"] == self.own(first), "wrong element type of an array")
            self.inferred(first)
        for item in items:
            require(self.tail(item["id"])["kind"] not in (24, 25), "unsupported place of an array")
            self.goes(item["id"], ty["element"], "element")
        return ty

    def kind_24(self, n, expected):
        items = self.list(n["first"])
        ty = self.elements(n, items, expected)
        require(n["type_id"] == expected or ty["array_kind"] == FIXED and ty["count"] == len(items),
                "wrong length of an array")
        if ty["array_kind"] == FIXED:
            require(ty["count"] == len(items), "wrong length of an array")

    def kind_25(self, n, expected):
        ty = self.elements(n, self.list(n["first"]), expected)
        self.goes(n["right"], I64, "array length")
        if ty["array_kind"] == FIXED:
            require(self.value(row(self.nodes, n["right"])) == ty["count"], "wrong length of an array")

    def kind_26(self, n, _):
        record = row(self.types, n["type_id"])
        fields = self.fields(record)
        require(record["kind"] == 8 and row(self.nodes, n["left"])["type_id"] == n["type_id"]
                and self.text(row(self.nodes, n["left"])) == self.text(row(self.nodes, record["declaration"])),
                "wrong type of a record")
        for binding in self.list(n["first"]):
            field = fields[binding["symbol"]]
            require(binding["type_id"] == field["type_id"], "wrong type of a field")
            self.goes(binding["right"], field["type_id"], "field")

    def kind_27(self, n, expected):
        require(self.left(n) == BOOL, "condition is not a Boolean")
        arms = [row(self.nodes, n[k]) for k in ("right", "third") if n[k] != -1]
        ty = n["type_id"]
        require(ty != -1 or self.leaves(n), "missing type of a conditional")
        for arm in arms:
            require(self.tail(arm["id"])["kind"] not in (24, 25), "unsupported place of an array")
            if ty in (VOID, -1):
                self.check(arm)
            else:
                self.goes(arm["id"], ty, "branch")
        if ty not in (VOID, -1):
            require(len(arms) == 2, "wrong type of a conditional")
            if ty != expected:
                self.settled(n, expected)

    def kind_45(self, n, _):
        source, target = self.left(n), n["type_id"]
        require(self.written(row(self.nodes, n["right"])) == target and self.number(source) and self.number(target),
                "wrong cast")

    # Statements

    def kind_11(self, n, expected):
        items = self.list(n["first"])
        # A block that control leaves early has no value.
        # The checker may also call a block void if it ends with a jump out of a loop.
        jump = items and items[-1]["kind"] in (34, 35) and n["type_id"] == VOID
        require((n["type_id"] == -1) == self.leaves(n) or jump, "wrong type of a block")
        require(self.tail(n["id"])["kind"] not in (24, 25), "unsupported place of an array")
        if n["type_id"] not in (VOID, -1, expected):
            self.settled(n, expected)
        for i, item in enumerate(items):
            value = i == len(items) - 1 and n["type_id"] not in (VOID, -1)
            if value:
                self.goes(item["id"], n["type_id"], "block value")
            else:
                self.check(item)

    def kind_10(self, n, _):
        if n["flags"] & MULTI:
            require(n["left"] == -1, "written type of several variables")
            self.check(row(self.nodes, n["right"]))
            types = self.results(row(self.nodes, n["right"])["type_id"])
            bindings = self.list(n["first"])
            require(len(types) == len(bindings), "wrong number of results")
            require(n["type_id"] in (types[0], row(self.nodes, n["right"])["type_id"]), "wrong type of a declaration")
            for ty, binding in zip(types, bindings):
                self.declared(binding, ty)
            return
        ty = n["type_id"]
        self.declared(n, ty)
        require(self.kind(ty) != 1, "variable without a value")
        if n["left"] != -1:
            require(self.same(self.written(row(self.nodes, n["left"])), ty), "wrong declared type")
        if n["right"] == -1:
            require(n["left"] != -1, "variable without a type")
        elif n["left"] != -1:
            self.goes(n["right"], ty, "initializer")
        else:
            require(self.right(n) == ty, "wrong inferred type")
            self.inferred(row(self.nodes, n["right"]))

    def inferred(self, value):
        """An inferred variable holds a copy, but growing arrays are borrowed."""
        t = row(self.types, value["type_id"])
        if t["kind"] == 7 and t["flags"] & OPTIONAL:
            # The compiler copies the record if it knows that the name is not
            # null here, so refuse a name that is compared with null anywhere.
            require(value["kind"] in (20, 21) or value["kind"] == 17 and value["symbol"] not in self.tested,
                    "borrow instead of a copy")
        elif t["kind"] == 7:
            array = row(self.types, t["element"])
            require(array["kind"] == 5 and array["array_kind"] == GROWING, "borrow instead of a copy")
        elif t["kind"] == 5 and t["array_kind"] == GROWING:
            require(value["kind"] in (20, 24, 25, 27), "copy instead of a borrow")

    def declared(self, n, ty):
        symbol = row(self.symbols, n["symbol"])
        require(n["type_id"] == symbol["type_id"] == ty and symbol["node"] == n["id"], "wrong type of a variable")

    def results(self, ty):
        t = row(self.types, ty)
        return [n["type_id"] for n in self.list(t["first"])] if t["kind"] == 13 else [ty]

    def kind_36(self, n, _):
        op = n["integer"]
        target = self.left(n)
        place = self.base(target) if op != 18 else target
        lhs = row(self.nodes, n["left"])
        if op == 18:
            require(self.writable(lhs, True), "assignment to a constant")
        elif self.kind(target) == 7:
            require(not row(self.types, target)["flags"] & CONST, "assignment through a const reference")
        else:
            require(self.writable(lhs, True), "assignment to a constant")
        if op in (18, 36):
            self.goes(n["right"], place, "assigned value")
            return
        require(self.number(place) and (n["right"] == -1) == (op in (34, 35)), "wrong update")
        if n["right"] == -1:
            require(self.integer(place), "wrong step")
        elif UPDATES[op] in SHIFTS:
            require(self.integer(place) and self.integer(self.right(n)), "wrong shift")
        else:
            require(UPDATES[op] in ARITHMETIC or self.integer(place), "wrong update")
            self.goes(n["right"], place, "operand")

    def kind_28(self, n, _):
        require(self.left(n) == BOOL, "condition is not a Boolean")
        self.right(n)

    def kind_30(self, n, _):
        self.right(n)

    def kind_29(self, n, _):
        source = row(self.nodes, n["left"])
        bindings = self.list(n["first"])
        if source["kind"] == 46:
            low, high = self.operands(source)
            [binding] = bindings
            require(self.alike([low, high]), "unsupported range")
            ty = binding["type_id"]
            self.declared(binding, ty)
            require(self.integer(ty) and ty == source["type_id"] == self.common([low, high], self.flexible)
                    and self.converts(low, ty) and self.converts(high, ty), "wrong range")
        else:
            self.check(source)
            array = row(self.types, self.base(source["type_id"]))
            if self.integer(source["type_id"]):
                self.declared(bindings[0], source["type_id"])
            else:
                require(array["kind"] in (5, 6), "wrong iterable")
                self.declared(bindings[0], array["element"])
            if len(bindings) == 2:
                self.declared(bindings[1], I64)
        self.right(n)

    def kind_33(self, n, _):
        decl = row(self.nodes, row(self.symbols, n["symbol"])["node"])
        result = row(self.types, decl["type_id"])["element"]
        values = self.list(n["first"])
        if n["flags"] & IMPLICIT:
            require(result == VOID, "missing result")
            for value in values:
                self.check(value)
            return
        types = [] if result == VOID else self.results(result)
        if len(values) == 1 and len(types) > 1:
            self.check(values[0])
            require(self.results(values[0]["type_id"]) == types, "wrong results")
            return
        require(len(types) == len(values), "wrong number of results")
        for value, ty in zip(values, types):
            self.goes(value["id"], ty, "result")

    def kind_34(self, n, _):
        pass

    kind_35 = kind_34


def collect(audit):
    """Check every body in scope and every copy. Templates have no types yet."""
    types = Types(audit)
    for n in audit.nodes:
        root = n["id"] if n["id"] in audit.functions else n["origin"]
        if n["kind"] != 3 or root not in audit.functions or n["id"] == root and n["flags"] & GENERIC:
            continue
        name, _, index = audit.functions[root]
        try:
            types.body(n["id"])
        except (ValueError, LookupError, RecursionError) as exc:
            raise ValueError(f"{audit.paths[index]} {name} types: {exc}") from exc
        types.counts["functions"] += 1
    types.arguments = {}
    for index in sorted(audit.scope):
        for n in audit.globals(index):
            try:
                types.check(n)
            except (ValueError, LookupError, RecursionError) as exc:
                raise ValueError(f"{audit.paths[index]} {types.text(n)} types: {exc}") from exc
            types.counts["globals"] += 1
    for i in types.pending:
        types.generated(i)
    return dict(+types.counts)
