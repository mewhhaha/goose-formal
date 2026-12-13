import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Finite.bend as F

# Check 0 through 123 by reduction. The last case covers the infinite tail.
def Laws.word_byte(c):
  F.prove(~Model.run, ~Laws.word, 124n, 0n, c, rest => {==})

def Safety.total(c):
  (Laws.word(c), Laws.word_byte(c))
