import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./FunctionCutoffSource.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat) ->
  {M.run(xs,ys,i,owner,token) == G.eval(C.tree(),C.inputs(xs,ys,i,owner,token),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i,owner,token),S.Exact{}),
    M.run(xs,ys,i,owner,token),N.source(xs,ys,i,owner,token,S.Exact{}))

def L.cutoff(xs,ys,i,owner,token):
  N.agreement(xs,ys,i,owner,token)

def Safety.total(xs,ys,i,owner,token,ok):
  +xs = xs
  +ys = ys
  +i = i
  +owner = owner
  +token = token
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(S.Value,M.run(xs,ys,i,owner,token),L.result(xs,ys,i,owner,token),N.agreement(xs,ys,i,owner,token)) :
    H.Total(True{},_)
  N.finite(n,xs,ys,i,owner,token,D.truth(N.valid(n,xs,ys,i,owner),ok))

def Safety.satisfiable():
  ([[0n]],[[0n]],0n,0n,1n,{==})
