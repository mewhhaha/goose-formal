import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Finite.bend as F
import ./Semantics.bend as S

def Laws.assignment_operation(i):
  F.words(~Model.run, ~Laws.expected, 47n, i, rest =>
    F.same(rest))

def Safety.total(i):
  (S.Word{Laws.expected(i)}, Laws.assignment_operation(i))
