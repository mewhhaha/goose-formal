import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Bits.bend as B
import ./Token.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.operation_integer(xs,v,t,ok):
  +xs = xs
  +v = v
  +t = t
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(12n),S.word(t))
  %Equal.sym(S.Value,call,N.result(xs,N.empty(12n,t)),N.initial(xs,12n,t,ok)) :
    {N.begin(xs,[N.Write{0n,S.word(v)}],_) == N.result(xs,N.literal(12n,t,v)) : S.Value}
  N.step(xs,N.empty(12n,t),N.literal(12n,t,v),0n,S.word(v),v,Nil{},{==},{==})

def Safety.total(xs,v,t,ok):
  +xs = xs
  +v = v
  +t = t
  (N.answer(xs,N.literal(12n,t,v)),L.operation_integer(xs,v,t,ok))

def Safety.satisfiable():
  (Nil{},(1n,(1n,{==})))

def Safety.calls(xs,v,t,ok):
  +xs = xs
  +v = v
  +t = t
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(12n),S.word(t))
  +flag = N.valid(t)
  %Equal.sym(S.Value,S.choose(S.bit(flag),call,S.Fault{}),call,N.forward(flag,call,T.yes(S.bit(flag),ok))) :
    {N.begin(xs,[N.Write{0n,S.word(v)}],_) == Model.run(xs,v,t) : S.Value}
  {==}
