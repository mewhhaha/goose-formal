import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./SearchCounter.bend as Q
import ./SearchCounterModel.bend as M
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S

def inputs(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {C.inputs(xs,serial,t,value) == E.env(xs,B.low(64n,serial),t,B.low(64n,value),G.EmptyEnv{}) : G.Env}:
  {==}

def translation(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {Model.run(xs,serial,t,value) == G.eval(C.tree(),C.inputs(xs,serial,t,value),S.Exact{}) : S.Value}:
  %Equal.sym(G.Env,C.inputs(xs,serial,t,value),E.env(xs,B.low(64n,serial),t,B.low(64n,value),G.EmptyEnv{}),inputs(xs,serial,t,value)) :
    {Model.run(xs,serial,t,value) == G.eval(C.tree(),_,S.Exact{}) : S.Value}
  M.translation(xs,B.low(64n,serial),t,B.low(64n,value),G.EmptyEnv{},P.masked(64n,serial),P.masked(64n,value))

def L.refer(xs,serial,channels,value,ok):
  +serial = serial
  +value = value
  M.referred(xs,B.low(64n,serial),channels,B.low(64n,value),P.masked(64n,serial),P.masked(64n,value),ok)

def Safety.total(xs,serial,channels,value,ok):
  +xs = xs
  +serial = serial
  +channels = channels
  +value = value
  (Q.outcome(Q.found(channels,B.low(64n,value)),xs,B.low(64n,serial),channels,B.low(64n,value)),L.refer(xs,serial,channels,value,ok))

def Safety.satisfiable():
  (Nil{},(0n,(Nil{},(0n,{==}))))
