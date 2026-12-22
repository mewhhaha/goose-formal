import Base
import ./Capture.bend as T
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardCache.bend as H
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as B
import ./GuardRule.bend as R
import ./Requires.bend as Q
import ./Semantics.bend as S

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,id),p) == R.result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +env : G.Env = G.EmptyEnv{}
  B.specialize(A.root(False{}),T.tree(),A.input(xs,ys,i,env),T.inputs(xs,ys,id),H.policy(False{},p),p,
    xs,ys,i,{==},{==},{==},B.run(False{},p,xs,ys,i,env,B.normal(p,xs,ys,i,env)))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,allowed: E.Allowed(xs,ys,id)) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}) ==
   R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +p : S.Policy = S.Exact{}
  +env : G.Env = G.EmptyEnv{}
  B.specialize(A.root(True{}),K.enforce(T.tree(),Q.rules()),A.input(xs,ys,i,env),T.inputs(xs,ys,id),H.policy(True{},p),p,
    xs,ys,i,{==},{==},{==},B.run(True{},p,xs,ys,i,env,B.ready(xs,ys,i,env,allowed)))
