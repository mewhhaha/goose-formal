import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Finite.bend as F
import ./Intervals.bend as I

def Laws.integer_ids(i):
  F.prove(~Model.run, ~Laws.expected, 12n, 0n, i, rest =>
    I.above(0n, 12n+rest, 2n, 9n, {==}, {==}))

def Safety.total(i):
  (Laws.expected(i), Laws.integer_ids(i))
