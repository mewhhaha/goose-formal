import Base
import ./Semantics.bend as S
import ./Comparison.bend as C
import ./Model.bend as Model

# cg_branch_cond uses a zero token as the fallback for an operation
# that cannot be inverted by this table.
def token(+op: Nat) -> Nat:
  match op:
    case 19n:
      20n
    case 20n:
      19n
    case 37n:
      38n
    case 38n:
      37n
    case 39n:
      42n
    case 40n:
      41n
    case 41n:
      40n
    case 42n:
      39n
    case _:
      0n

law mapping:
  for op: Nat
  {Model.run(op) == S.word(token(op)) : S.Value}

# Total order is essential. There is no unordered floating-point case.
law negated:
  for op: C.Test
  for order: Cmp
  {C.evaluate(Model.run(C.token(op)), order) == S.bit(Bool.not(C.holds(op, order))) : S.Value}
