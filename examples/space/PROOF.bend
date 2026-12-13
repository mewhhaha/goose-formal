import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Finite.bend as F

def Laws.whitespace(c):
  F.prove(~Model.run, ~Laws.space, 33n, 0n, c, rest => {==})

def Safety.total(c):
  (Laws.space(c), Laws.whitespace(c))
