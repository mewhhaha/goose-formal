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
import ./TokenRanges.bend as O
import ./NSAliasSource.bend as P

def translation(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat) ->
  {M.run(data,xs,ys,root,aliases,token) == G.eval(C.tree(),C.inputs(data,xs,ys,root,aliases,token),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,xs,ys,root,aliases,token),S.Exact{}),
    M.run(data,xs,ys,root,aliases,token),P.agrees(False{},data,xs,ys,root,aliases,token,S.Exact{}))

def L.lookup(data,xs,ys,root,aliases,token):
  P.agreement(data,xs,ys,root,aliases,token)

def Safety.total(data,xs,ys,root,aliases,token,allowed):
  +data = data
  +xs = xs
  +ys = ys
  +root = root
  +aliases = aliases
  +token = token
  +j = D.value(ys,root,4n)
  +n : Nat = 1n+S.rows(ys)
  %Equal.sym(S.Value,M.run(data,xs,ys,root,aliases,token),L.result(data,xs,ys,root,aliases,token),P.agreement(data,xs,ys,root,aliases,token)) : H.Total(True{},_)
    P.complete(aliases,Cmp.is_lt(Z.compare(root,0n)),Nat.is_lt(root,S.rows(ys)),O.valid(xs,S.count(data)),ys,j,
      L.scan(n,data,xs,ys,token,j),allowed,views => path => P.finite(n,data,xs,ys,token,j,[],views,path))

def Safety.satisfiable():
  ([],[],[],0n,False{},0n,{==})

def Safety.calls(data,xs,ys,root,aliases,token,allowed):
  +data = data
  +xs = xs
  +ys = ys
  +root = root
  +aliases = aliases
  +token = token
  +env = C.inputs(data,xs,ys,root,aliases,token)
  Equal.trans(S.Value,G.eval(P.tree(True{}),env,S.Exact{}),M.run(data,xs,ys,root,aliases,token),G.eval(C.tree(),env,S.Exact{}),
    P.agrees(True{},data,xs,ys,root,aliases,token,S.Exact{}),translation(data,xs,ys,root,aliases,token))
