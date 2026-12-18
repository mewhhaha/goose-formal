import Base
import ./LayoutSchedule.bend as J
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Contracts.bend as K
import ./Requires.bend as T
import ./Capture.bend as C
import ./SizeClass.bend as D
import ./SizeSource.bend as U
import ./SizeCheckQuery.bend as A

def result(depth: Nat,links: Nat,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  D.value(xs,D.run(S.schedule(depth,links),S.Exact{},xs,ys,D.At{S.bits64(i)},D.Class0{}))

def run(+depth: Nat,+links: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.execute(A.tree(depth,links),C.inputs(xs,ys,i),S.Exact{}) == result(depth,links,xs,ys,i) : S.Value}:
  +s = S.schedule(depth,links)
  %A.schedule(depth,links) :
    {G.execute(_,C.inputs(xs,ys,i),S.Exact{}) == result(depth,links,xs,ys,i) : S.Value}
  A.induction(s,True{},xs,J.schedule(depth,links))(ys,S.bits64(i),G.EmptyEnv{})

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.prepare(K.enforce(C.tree(),T.rules()),C.inputs(xs,ys,i)) ==
    G.Block{A.tree(1n+S.rows(ys),1n+S.rows(xs))} : G.Expr}:
  {==}

# Peel the outer block without normalizing the instrumented statement
# tree on symbolic data.
def enter(+src: G.Expr,+env: G.Env,+next: G.Expr,+out: S.Value,
          eq: {G.prepare(src,env) == G.Block{next} : G.Expr},
          ok: {G.execute(next,env,S.Exact{}) == out : S.Value}) ->
  {G.eval(src,env,S.Exact{}) == out : S.Value}:
  %Equal.sym(G.Expr,G.prepare(src,env),G.Block{next},eq) :
    {G.execute(_,env,S.Exact{}) == out : S.Value}
  ok

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(K.enforce(C.tree(),T.rules()),C.inputs(xs,ys,i),S.Exact{}) ==
    D.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +input = C.inputs(xs,ys,i)
  enter(K.enforce(C.tree(),T.rules()),input,A.tree(depth,links),D.result(S.Exact{},xs,ys,S.bits64(i)),
    prepared(xs,ys,i),run(depth,links,xs,ys,i))

def calls(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(K.enforce(C.tree(),T.rules()),C.inputs(xs,ys,i),S.Exact{}) ==
   G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +input = C.inputs(xs,ys,i)
  +actual = G.eval(C.tree(),input,S.Exact{})
  +with_checks = G.eval(K.enforce(C.tree(),T.rules()),input,S.Exact{})
  +out = D.result(S.Exact{},xs,ys,S.bits64(i))
  Equal.trans(S.Value,with_checks,out,actual,exact(xs,ys,i),
    Equal.sym(S.Value,actual,out,U.source(S.Exact{},xs,ys,i)))
