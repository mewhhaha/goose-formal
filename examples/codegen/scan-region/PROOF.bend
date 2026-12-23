import Base
import ./LAWS.bend as L
import ./ScanRegion.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.region(xs,ys,cap,len,over,worker,node,value,ok):
  match worker:
    case True{}: R.correct(True{},xs,ys,cap,len,over,S.bits64(node),value,ok)
    case False{}: R.correct(False{},xs,ys,cap,len,over,S.bits64(node),value,ok)

def Safety.total(xs,ys,cap,len,over,worker,node,value,ok):
  (R.update(worker,xs,ys,cap,len,over,S.bits64(node),value),L.region(xs,ys,cap,len,over,worker,node,value,ok))

def Safety.satisfiable():
  ([[0n]],([[0n],[0n]],(1n,(0n,(False{},(True{},(0n,(1n,{==}))))))))
