import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Contracts.bend as K
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q
import ./DeferModel.bend as V
import ./DeferSource.bend as X
import ./DeferTotal.bend as F

def Laws.defer_body(nodes,symbols,stack,start,count):
  V.run(nodes,symbols,stack,start,count)

def translation(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat) ->
  {M.run(nodes,symbols,stack,start,count) == S.predicate(G.eval(C.tree(),C.inputs(nodes,symbols,stack,start,count),S.Exact{})) : Maybe<&2,Bool>}:
  +r = Q.result(S.Exact{},nodes,symbols,stack,start,count)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(nodes,symbols,stack,start,count),S.Exact{}),E.value(r),X.source(nodes,symbols,stack,start,count,S.Exact{})) :
    {M.run(nodes,symbols,stack,start,count) == S.predicate(_) : Maybe<&2,Bool>}
  %Equal.sym(E.Answer(),S.predicate(E.value(r)),r,V.observed(r)) : {M.run(nodes,symbols,stack,start,count) == _ : Maybe<&2,Bool>}
  V.run(nodes,symbols,stack,start,count)

def Safety.total(nodes,symbols,stack,start,count,ok):
  +nodes = nodes
  +symbols = symbols
  +stack = stack
  +start = start
  +count = count
  %Equal.sym(E.Answer(),M.run(nodes,symbols,stack,start,count),Q.result(S.Exact{},nodes,symbols,stack,start,count),V.run(nodes,symbols,stack,start,count)) :
    (&b:Bool -> {_ == Some{b} : Maybe<&2,Bool>})
  F.total(nodes,symbols,stack,start,count,ok)

def Safety.satisfiable():
  F.none_open(0n,{==})
