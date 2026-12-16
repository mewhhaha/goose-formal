import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Bits.bend as B
import ./Token.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.operation_binary(xs,op,l,r,t,ok):
  +xs = xs
  +op = op
  +l = l
  +r = r
  +t = t
  +ok = ok
  tok = N.left(N.valid(t),S.choose(S.bit(N.valid(l)),S.bit(N.valid(r)),S.bit(False{})),ok)
  rest = N.right(N.valid(t),S.choose(S.bit(N.valid(l)),S.bit(N.valid(r)),S.bit(False{})),ok)
  +rest = rest
  lok = N.left(N.valid(l),S.bit(N.valid(r)),rest)
  rok = N.right(N.valid(l),S.bit(N.valid(r)),rest)
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(19n),S.word(t))
  %Equal.sym(S.Value,call,N.result(xs,N.empty(19n,t)),N.initial(xs,19n,t,tok)) :
    {N.begin(xs,[N.Write{7n,N.narrow(l)},N.Write{8n,N.narrow(r)},N.Write{0n,S.word(op)}],_) == N.result(xs,N.binary(t,op,l,N.low(r))) : S.Value}
  N.set_binary(xs,op,l,r,t,N.narrow(l),N.narrow(r),N.cast(l,lok),N.cast(r,rok))

def Safety.total(xs,op,l,r,t,ok):
  +xs = xs
  +op = op
  +l = l
  +r = r
  +t = t
  (N.answer(xs,N.binary(t,op,l,N.low(r))),L.operation_binary(xs,op,l,r,t,ok))

def Safety.satisfiable():
  (Nil{},(1n,(1n,(1n,(1n,{==})))))

def Safety.calls(xs,op,l,r,t,ok):
  +xs = xs
  +op = op
  +l = l
  +r = r
  +t = t
  tok = N.left(N.valid(t),S.choose(S.bit(N.valid(l)),S.bit(N.valid(r)),S.bit(False{})),ok)
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(19n),S.word(t))
  +flag = N.valid(t)
  %Equal.sym(S.Value,S.choose(S.bit(flag),call,S.Fault{}),call,N.forward(flag,call,T.yes(S.bit(flag),tok))) :
    {N.begin(xs,[N.Write{7n,N.narrow(l)},N.Write{8n,N.narrow(r)},N.Write{0n,S.word(op)}],_) == Model.run(xs,op,l,r,t) : S.Value}
  {==}
