import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./ResolveSource.bend as P

def translation(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +sym: Nat) ->
  {M.run(data,xs,ys,ts,ss,sym) == G.eval(C.tree(),C.inputs(data,xs,ys,ts,ss,sym),S.Exact{}) : S.Value}:
  +source = G.eval(C.tree(),C.inputs(data,xs,ys,ts,ss,sym),S.Exact{})
  Equal.trans(S.Value,M.run(data,xs,ys,ts,ss,sym),L.result(data,xs,ys,ts,ss,sym),source,P.agreement(P.Model{},data,xs,ys,ts,ss,sym),
    Equal.sym(S.Value,source,L.result(data,xs,ys,ts,ss,sym),P.agreement(P.Source{False{},S.Exact{}},data,xs,ys,ts,ss,sym)))

def L.resolved(data,xs,ys,ts,ss,sym):
  P.agreement(P.Model{},data,xs,ys,ts,ss,sym)

def Safety.total(data,xs,ys,ts,ss,sym,allowed):
  +data = data
  +xs = xs
  +ys = ys
  +ts = ts
  +ss = ss
  +sym = sym
  %Equal.sym(S.Value,M.run(data,xs,ys,ts,ss,sym),L.result(data,xs,ys,ts,ss,sym),P.agreement(P.Model{},data,xs,ys,ts,ss,sym)) : H.Total(True{},_)
    P.total(data,xs,ys,ts,ss,sym,allowed)

# A component symbol that already has a field needs nothing else.
def Safety.satisfiable():
  ([],[],[],[],[[]],0n,{==})

def Safety.calls(data,xs,ys,ts,ss,sym,allowed):
  +data = data
  +xs = xs
  +ys = ys
  +ts = ts
  +ss = ss
  +sym = sym
  +checked = P.run(P.Source{True{},S.Exact{}},data,xs,ys,ts,ss,sym)
  +source = G.eval(C.tree(),C.inputs(data,xs,ys,ts,ss,sym),S.Exact{})
  Equal.trans(S.Value,checked,L.result(data,xs,ys,ts,ss,sym),source,P.agreement(P.Source{True{},S.Exact{}},data,xs,ys,ts,ss,sym),
    Equal.sym(S.Value,source,L.result(data,xs,ys,ts,ss,sym),P.agreement(P.Source{False{},S.Exact{}},data,xs,ys,ts,ss,sym)))
