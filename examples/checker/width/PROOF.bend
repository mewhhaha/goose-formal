import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Finite.bend as F
import ./Semantics.bend as S

def Laws.integer_width(i):
  F.words(~Model.run, ~Laws.expected, 12n, i, rest =>
    {==})

def Safety.total(i):
  (S.Word{Laws.expected(i)}, Laws.integer_width(i))
