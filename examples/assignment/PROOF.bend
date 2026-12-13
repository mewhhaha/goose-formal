import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Finite.bend as F
import ./Intervals.bend as I

def Laws.assignment_tokens(i):
  F.prove(~Model.run, ~Laws.expected, 47n, 0n, i, rest =>
    I.above(2n, 47n+rest, 26n, 33n, {==}, {==}))

def Safety.total(i):
  (Laws.expected(i), Laws.assignment_tokens(i))
