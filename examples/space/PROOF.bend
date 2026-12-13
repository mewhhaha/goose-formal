import Base
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Finite.bend as F

def Laws.whitespace(c):
  F.prove(~Model.run, ~Laws.space, 33n, 0n, c, rest => {==})
