import Base
import ./LAWS.bend as L
import ./PackedMemo.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.write(xs,id,p,v,frozen,ok):
  P.correct(frozen,xs,S.bits64(id),S.bits64(p),S.bits64(v),ok)

def Safety.total(xs,id,p,v,frozen,ok):
  +xs = xs
  +id = id
  +p = p
  +v = v
  +frozen = frozen
  (P.result(xs,S.bits64(id),S.bits64(p),S.bits64(v),frozen),L.write(xs,id,p,v,frozen,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,(3n,(False{},{==})))))
