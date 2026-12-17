import Base
import ./Bits.bend as B
import ./Event.bend as E
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.meta(frame,query,flag,state,ok):
  match flag:
    case True{}: E.cast(L.pack(frame,query,True{},state),ok)
    case False{}: E.cast(L.pack(frame,query,False{},state),ok)

def Safety.total(frame,query,flag,state,ok):
  +frame = frame
  +query = query
  +flag = flag
  +state = state
  (S.Word{B.low(32n,L.pack(frame,query,flag,state))},L.meta(frame,query,flag,state,ok))

def Safety.satisfiable():
  (0n,(0n,(False{},(0n,{==}))))
