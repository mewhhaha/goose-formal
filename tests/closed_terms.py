"""Evaluate closed Bend data in tests only. Never used to grant a proof verdict."""
import operator

from proof_terms import Book, Reader, Term, Unsupported, wrap


ARITHMETIC = {"Nat.mul": operator.mul, "Nat.add": operator.add, "Nat.sub": operator.sub,
              "Nat.div": operator.floordiv, "Nat.mod": operator.mod}


class ClosedBook(Book):
    """Use compact naturals for large bit patterns in otherwise ordinary exported terms.

    Ground terms need no branch search. Only arithmetic, parity and halving
    use Python integers. Comparisons of signed words still run the exported
    sign test, and column reads, schedules and branching use the original terms.
    """

    def data(self, value):
        value = super().data(value)
        if type(value) is int:
            return wrap("Zero") if not value else wrap("Succ", value - 1)
        return value

    def quote(self, value):
        value = self.force(value)
        if type(value) is int:
            return Term("#", (value,))
        return super().quote(value)

    def number(self, value):
        term = self.quote(value)
        if term.name != "#":
            raise Unsupported("expected a closed natural")
        return term.args[0]

    def invoke(self, fn, args):
        self.fuel -= 1
        if self.fuel < 0:
            raise Unsupported("reduction limit")
        if fn not in self.raw:
            raise Unsupported(f"unknown function {fn}")
        if fn in ("Bits_3a_half", "Bits_3a_odd"):
            n = self.number(args[0])
            return n // 2 if fn == "Bits_3a_half" else wrap("True" if n % 2 else "False")
        if fn == "Nat.cmp":
            x, y = map(self.number, args)
            return wrap("LT" if x < y else "GT" if x > y else "EQ")
        if fn in ARITHMETIC:
            x, y = map(self.number, args)
            if not y and fn in ("Nat.div", "Nat.mod"):
                raise Unsupported("zero divisor")
            return max(0, ARITHMETIC[fn](x, y))
        if fn not in self.functions:
            self.functions[fn] = Reader(self.raw[fn]).expression()
        return self.evaluate(self.functions[fn], (), list(reversed(args)))


class DifferenceBook(ClosedBook):
    """Cancel common successors in one step and evaluate the exported base case."""
    def invoke(self, fn, args):
        if fn == "Semantics_3a_difference":
            # The bit patterns of two negative i64 numbers can both be near
            # 2^64. Each successor pair reduces to the two predecessors.
            width, x, y = args
            a, b = self.number(x), self.number(y)
            common = min(a, b)
            args = width, a - common, b - common
        return super().invoke(fn, args)
