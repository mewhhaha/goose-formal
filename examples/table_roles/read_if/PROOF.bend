import Base
import ./Semantics.bend as S
import ./TableRoles.bend as R
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.read_if(xs,ys,i,active,ok):
  match active:
    case True{}: R.exact(xs,ys,i,ok)
    case False{}: {==}

def Safety.total(xs,ys,i,active,ok):
  +xs = xs
  +ys = ys
  +i = i
  +active = active
  (R.answer(xs,ys,i,active,0n),L.read_if(xs,ys,i,active,ok))

def Safety.satisfiable():
  ([[13n,2n]],([[7n,3n]],(0n,(True{},{==}))))
