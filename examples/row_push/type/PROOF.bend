import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Bits.bend as B
import ./Token.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.operation_type(xs,x,t,ok):
  +xs = xs
  +x = x
  +t = t
  +ok = ok
  tok = N.left(N.valid(t),S.bit(N.valid(x)),ok)
  xok = N.right(N.valid(t),S.bit(N.valid(x)),ok)
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(38n),S.word(t))
  %Equal.sym(S.Value,call,N.result(xs,N.empty(38n,t)),N.initial(xs,38n,t,tok)) :
    {N.begin(xs,[N.Write{10n,N.narrow(x)}],_) == N.result(xs,N.typed(x,t)) : S.Value}
  N.step(xs,N.empty(38n,t),N.typed(x,t),10n,N.narrow(x),B.low(32n,x),Nil{},N.cast(x,xok),{==})

def Safety.total(xs,x,t,ok):
  +xs = xs
  +x = x
  +t = t
  (N.answer(xs,N.typed(x,t)),L.operation_type(xs,x,t,ok))

def Safety.satisfiable():
  (Nil{},(1n,(1n,{==})))

def Safety.calls(xs,x,t,ok):
  +xs = xs
  +x = x
  +t = t
  tok = N.left(N.valid(t),S.bit(N.valid(x)),ok)
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(38n),S.word(t))
  +flag = N.valid(t)
  %Equal.sym(S.Value,S.choose(S.bit(flag),call,S.Fault{}),call,N.forward(flag,call,T.yes(S.bit(flag),tok))) :
    {N.begin(xs,[N.Write{10n,N.narrow(x)}],_) == Model.run(xs,x,t) : S.Value}
  {==}
