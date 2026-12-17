import Base
import ./LAWS.bend as L
import ./MemoInsert.bend as I
import ./Safety.bend as Safety

def L.write(xs,id,k,v,ok):
  I.proof(xs,id,k,v,ok)

def Safety.total(xs,id,k,v,ok):
  +xs = xs
  +id = id
  +k = k
  +v = v
  (I.result(xs,id,k,v),L.write(xs,id,k,v,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,(0n,{==}))))
