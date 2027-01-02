import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SignedOffset.bend as O

def L.outcome(x,valid):
  O.outcome(31n,x,999n,Unit{},valid)

def L.value(x,allowed):
  O.allowed(31n,x,999n,Unit{},allowed)

def Safety.total(x,allowed):
  +x = x
  (S.Word{O.answer(32n,999n,x)},L.value(x,allowed))

def Safety.satisfiable():
  (0n,{==})
