import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Bits.bend as B
import ./Token.bend as T
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.operation_bool(xs,v,t,ok):
  +xs = xs
  +v = v
  +t = t
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(15n),S.word(t))
  %Equal.sym(S.Value,call,N.result(xs,N.empty(15n,t)),N.initial(xs,15n,t,ok)) :
    {N.guarded(xs,v,_) == N.result(xs,Bool.pick(List<&2,S.Cell>,v,N.literal(15n,t,1n),N.empty(15n,t))) : S.Value}
  N.branch(xs,v,N.empty(15n,t))

def Safety.total(xs,v,t,ok):
  +xs = xs
  +v = v
  +t = t
  (N.answer(xs,Bool.pick(List<&2,S.Cell>,v,N.literal(15n,t,1n),N.empty(15n,t))),L.operation_bool(xs,v,t,ok))

def Safety.satisfiable():
  (Nil{},(True{},(1n,{==})))

def Safety.calls(xs,v,t,ok):
  +xs = xs
  +v = v
  +t = t
  +call = Model.callee0(S.put(4n,S.table(xs),S.blank()),S.word(15n),S.word(t))
  +flag = N.valid(t)
  %Equal.sym(S.Value,S.choose(S.bit(flag),call,S.Fault{}),call,N.forward(flag,call,T.yes(S.bit(flag),ok))) :
    {N.guarded(xs,v,_) == Model.run(xs,v,t) : S.Value}
  {==}
