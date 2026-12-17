import Base
import ./FlagField.bend as F
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.valid(xs,id,ok):
  +xs = xs
  +id = id
  F.reads(xs,id,21n,F.observe(21n,10n,F.flags(xs,id)),ok)

def Safety.total(xs,id,ok):
  +xs = xs
  +id = id
  (F.valid(xs,id,21n),L.valid(xs,id,ok))

def Safety.satisfiable():
  ([[0n,0n]],0n,{==})
