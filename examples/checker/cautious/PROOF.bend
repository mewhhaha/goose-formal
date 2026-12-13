import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Finite.bend as F

def Laws.cautious_answers(i):
  F.prove(~Model.run, ~Laws.expected, 7n, 0n, i, rest =>
    {==})

def Safety.total(i):
  (Laws.expected(i), Laws.cautious_answers(i))
