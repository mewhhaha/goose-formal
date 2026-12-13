import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Finite.bend as F
import ./Intervals.bend as I

def Laws.array_members(i):
  F.prove(~Model.run, ~Laws.expected, 41n, 0n, i, rest =>
    I.above(0n, 41n+rest, 23n, 40n, {==}, {==}))

def Safety.total(i):
  (Laws.expected(i), Laws.array_members(i))
