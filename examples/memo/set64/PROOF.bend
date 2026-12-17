import Base
import ./Model.bend as Model
import ./MemoField.bend as F
import ./LAWS.bend as L
import ./PackedMemo.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.publish(xs,id,p,v,frozen,ok):
  match v:
    case True{}: P.setter(True{},xs,S.bits64(id),S.bits64(p),frozen,ok)
    case False{}: P.setter(False{},xs,S.bits64(id),S.bits64(p),frozen,ok)

def Safety.total(xs,id,p,v,frozen,ok):
  +xs = xs
  +id = id
  +p = p
  +v = v
  +frozen = frozen
  (P.set(v,xs,S.bits64(id),S.bits64(p),frozen),L.publish(xs,id,p,v,frozen,ok))

def Safety.satisfiable():
  ([[]],(0n,(0n,(True{},(False{},{==})))))

def L.isolated(xs,id,p,v,extra,room,ok):
  +xs = xs
  +id = id
  +p = p
  +v = v
  %F.isolated(xs,S.bits64(id),S.bits64(p),v,extra,room) :
    {Model.run(xs,id,p,v,False{}) == S.Good{_} : S.Value}
  L.publish(xs,id,p,v,False{},ok)
