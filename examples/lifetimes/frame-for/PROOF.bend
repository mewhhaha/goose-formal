import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./FrameForSource.bend as N
def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat) ->
  {M.run(xs,ys,f,island,key) == G.eval(C.tree(),C.inputs(xs,ys,f,island,key),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,f,island,key),S.Exact{}),
    M.run(xs,ys,f,island,key),N.source(xs,ys,f,island,key,S.Exact{}))

def L.frame(xs,ys,f,island,key):
  N.agreement(xs,ys,f,island,key)

def Safety.total(xs,ys,f,island,key,ok):
  +xs = xs
  +ys = ys
  +f = f
  +island = island
  +key = key
  +owner = D.value(xs,key,7n)
  +n : Nat = 1n+S.rows(ys)
  %Equal.sym(S.Value,M.run(xs,ys,f,island,key),L.result(xs,ys,f,island,key),N.agreement(xs,ys,f,island,key)) :
    H.Total(True{},_)
  N.complete(Nat.is_lt(key,S.rows(xs)),N.valid(n,ys,[],f),Bool.or(L.flags(xs,key),Cmp.is_lt(Z.compare(owner,0n))),
    L.scan(n,ys,f,island,owner,f),ok,path => N.finite(n,ys,f,island,owner,[],f,path))

def Safety.satisfiable():
  ([[0n]],[[],[0n,0n]],1n,1n,0n,{==})
