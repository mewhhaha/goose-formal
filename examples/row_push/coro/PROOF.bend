import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Bits.bend as B
import ./Token.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.coro_ident(xs,t,x,ok):
  +xs = xs
  +t = t
  +x = x
  +ok = ok
  tok = N.left(N.valid(t),S.bit(N.valid(x)),ok)
  xok = N.right(N.valid(t),S.bit(N.valid(x)),ok)
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(17n),S.word(t))
  %Equal.sym(S.Value,call,N.result(xs,N.empty(17n,t)),N.initial(xs,17n,t,tok)) :
    {N.begin(xs,[N.Write{11n,N.narrow(x)},N.Write{13n,S.word(1n)},N.Write{0n,S.word(t)}],_) == N.result(xs,N.variable(t,x,S.Scalar{1n},t)) : S.Value}
  N.set_variable(xs,t,x,N.narrow(x),N.cast(x,xok))

def Safety.total(xs,t,x,ok):
  +xs = xs
  +t = t
  +x = x
  (N.answer(xs,N.variable(t,x,S.Scalar{1n},t)),L.coro_ident(xs,t,x,ok))

def Safety.satisfiable():
  (Nil{},(1n,(1n,{==})))

def Safety.calls(xs,t,x,ok):
  +xs = xs
  +t = t
  +x = x
  tok = N.left(N.valid(t),S.bit(N.valid(x)),ok)
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(17n),S.word(t))
  +flag = N.valid(t)
  %Equal.sym(S.Value,S.choose(S.bit(flag),call,S.Fault{}),call,N.forward(flag,call,T.yes(S.bit(flag),tok))) :
    {N.begin(xs,[N.Write{11n,N.narrow(x)},N.Write{13n,S.word(1n)},N.Write{0n,S.word(t)}],_) == Model.run(xs,t,x) : S.Value}
  {==}
