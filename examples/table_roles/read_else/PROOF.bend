import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.read_else(xs,ys,i,skip,ok):
  match skip:
    case True{}: {==}
    case False{}: R.exact(xs,ys,i,ok)

def Safety.total(xs,ys,i,skip,ok):
  +xs = xs
  +ys = ys
  +i = i
  +skip = skip
  (R.answer(xs,ys,i,Bool.not(skip),i),L.read_else(xs,ys,i,skip,ok))

def Safety.satisfiable():
  ([[13n,2n]],([[7n,3n]],(0n,(False{},{==}))))
