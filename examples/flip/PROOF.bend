import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Comparison.bend as C
import ./Finite.bend as F
import ./LAWS.bend as Laws

def Laws.mapping(op):
  F.words(~Model.run, ~Laws.token, 43n, op, rest => F.same(rest))

def Safety.total(op):
  (S.Word{Laws.token(op)}, Laws.mapping(op))

def Laws.swapped(op, order):
  match op order:
    case C.EqualTo{} LT{}:
      {==}
    case C.EqualTo{} EQ{}:
      {==}
    case C.EqualTo{} GT{}:
      {==}
    case C.UnequalTo{} LT{}:
      {==}
    case C.UnequalTo{} EQ{}:
      {==}
    case C.UnequalTo{} GT{}:
      {==}
    case C.Less{} LT{}:
      {==}
    case C.Less{} EQ{}:
      {==}
    case C.Less{} GT{}:
      {==}
    case C.Greater{} LT{}:
      {==}
    case C.Greater{} EQ{}:
      {==}
    case C.Greater{} GT{}:
      {==}
    case C.AtMost{} LT{}:
      {==}
    case C.AtMost{} EQ{}:
      {==}
    case C.AtMost{} GT{}:
      {==}
    case C.AtLeast{} LT{}:
      {==}
    case C.AtLeast{} EQ{}:
      {==}
    case C.AtLeast{} GT{}:
      {==}
    case C.Same{} LT{}:
      {==}
    case C.Same{} EQ{}:
      {==}
    case C.Same{} GT{}:
      {==}
    case C.Different{} LT{}:
      {==}
    case C.Different{} EQ{}:
      {==}
    case C.Different{} GT{}:
      {==}
