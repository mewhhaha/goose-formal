import Base
import ./FlagField.bend as F
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.mark(xs,id,ok):
  +xs = xs
  +id = id
  +x = F.flags(xs,id)
  F.writes(xs,id,20n,11n,
    %F.frame(20n,11n,x) : {F.marked_word(20n,x) == B.value(_) : Nat} {==},ok)

def Safety.total(xs,id,ok):
  +xs = xs
  +id = id
  (F.after(xs,id,20n,11n),L.mark(xs,id,ok))

def Safety.satisfiable():
  ([[0n,0n]],0n,{==})
