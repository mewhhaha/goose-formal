import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./SizeMeaning.bend as X
import ./LayoutSchedule.bend as J
import ./SizePlan.bend as P
import ./FieldAgreement.bend as F
import ./QueryAgreement.bend as Q
import ./SizeClass.bend as D

# Classify under the actual caller bindings, including the pre-guard
# record and any earlier local variables. The model uses the same
# ranked schedule with an empty outer environment.
def size(+depth: Nat,+links: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(Q.tree(depth,links),P.environment(xs,ys,i,env),p) ==
   D.value(xs,D.run(S.schedule(depth,links),p,xs,ys,D.At{i},D.Class0{})) : S.Value}:
  +s = S.schedule(depth,links)
  %P.source(depth,links) :
    {G.execute(_,P.environment(xs,ys,i,env),p) == D.value(xs,D.run(s,p,xs,ys,D.At{i},D.Class0{})) : S.Value}
  X.induction(s,True{},p,xs,J.schedule(depth,links))(ys,i,env)

def classifies(+depth: Nat,+links: Nat,+xs: List<&2,List<&2,Nat>>,
                +ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.query(S.schedule(depth,links),P.input(xs,ys),S.word(i),S.Fault{}) ==
   D.value(xs,D.run(S.schedule(depth,links),S.Exact{},xs,ys,D.At{i},D.Class0{})) : S.Value}:
  +s = S.schedule(depth,links)
  %Equal.sym(S.Value,N.query(s,P.input(xs,ys),S.word(i),S.Fault{}),
    G.execute(Q.tree(depth,links),P.environment(xs,ys,i,G.EmptyEnv{}),S.Exact{}),
    F.use(s,Q.tree(depth,links),Q.theorem(depth,links),P.input(xs,ys),S.word(i),G.EmptyEnv{})) :
    {_ == D.value(xs,D.run(s,S.Exact{},xs,ys,D.At{i},D.Class0{})) : S.Value}
  size(depth,links,S.Exact{},xs,ys,i,G.EmptyEnv{})
