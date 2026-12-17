import Base
import ./LAWS.bend as L
import ./MemoInsert.bend as I
import ./Safety.bend as Safety

def L.write(xs,id,k,b,ok):
  match b:
    case True{}: I.proof(xs,id,k,2n,ok)
    case False{}: I.proof(xs,id,k,1n,ok)

def Safety.total(xs,id,k,b,ok):
  +xs = xs
  +id = id
  +k = k
  +b = b
  (I.result(xs,id,k,Bool.pick(Nat,b,2n,1n)),L.write(xs,id,k,b,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,(False{},{==}))))
