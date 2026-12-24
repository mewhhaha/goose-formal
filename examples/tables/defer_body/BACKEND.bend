import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q
import ./DeferFrame.bend as P
import ./DeferSource.bend as X
import ./DeferWasm.bend as Y

def bare(+code: W.Code, +t: P.Tables, +m: Nat, +outer: Nat, +inner: Nat, small: {P.frame() == W.allowance(code) : Nat}) ->
  {W.observe(P.go(W.budgeted(code,outer,inner,[]),Y.initial(t),m)) == W.nested_loops(code,Y.params(t),m,outer,inner,[]) : S.Value}:
  %small : {W.observe(P.go(W.budgeted(code,outer,inner,[]),Y.initial(t),m)) == W.observe(W.nested_within(W.budgeted(code,outer,inner,[]),Y.initial(t),m,_)) : S.Value}
  {==}

def ran(+t: P.Tables, +m: Nat, +outer: Nat, +inner: Nat) ->
  {W.nested_loops(T.code(),Y.params(t),m,outer,inner,[]) ==
   E.value(Q.entries(outer,inner,S.Modulo{m},P.nodes(t),P.symbols(t),P.stack(t),P.start(t),Q.previous(P.count(t)))) : S.Value}:
  %bare(T.code(),t,m,outer,inner,{==}) : {_ == E.value(Q.entries(outer,inner,S.Modulo{m},P.nodes(t),P.symbols(t),P.stack(t),P.start(t),Q.previous(P.count(t)))) : S.Value}
  Y.answers(outer,inner,t,m)

def T.execution(nodes,symbols,stack,start,count,p,c,d0,h0,d1,h1,d2,m):
  +nodes = nodes
  +symbols = symbols
  +stack = stack
  +start = start
  +count = count
  +m = m
  +t : P.Tables = P.Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(nodes,symbols,stack,start,count),S.Modulo{m}),E.value(Q.result(S.Modulo{m},nodes,symbols,stack,start,count)),
      X.source(nodes,symbols,stack,start,count,S.Modulo{m})) :
    {W.nested_loops(T.code(),Y.params(t),m,1n+S.rows(stack),1n+S.rows(nodes),[]) == _ : S.Value}
  ran(t,m,1n+S.rows(stack),1n+S.rows(nodes))
