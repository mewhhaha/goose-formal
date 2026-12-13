import Base
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Finite.bend as F

def Laws.unsigned_ids(i):
  F.prove(~Model.run, ~Laws.expected, 12n, 0n, i, rest =>
    {==})

def Safety.total(i):
  (Laws.expected(i), Laws.unsigned_ids(i))
