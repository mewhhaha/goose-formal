import Base
import ./Semantics.bend as S
import ./Comparison.bend as C
import ./Model.bend as Model

# Swap < with > and <= with >=. Equality and all unrelated tokens pass through.
def token(+op: Nat) -> Nat:
  match op:
    case 39n:
      40n
    case 40n:
      39n
    case 41n:
      42n
    case 42n:
      41n
    case other:
      other

law mapping:
  for op: Nat
  {Model.run(op) == S.word(token(op)) : S.Value}

# Evaluating the transformed test with the operands exchanged gives
# exactly the original branch decision for every three-way ordering.
law swapped:
  for op: C.Test
  for order: Cmp
  {C.evaluate(Model.run(C.token(op)), C.reverse(order)) == S.bit(C.holds(op, order)) : S.Value}
