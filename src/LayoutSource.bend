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
import ./ImageAgreement.bend as A
import ./ImageRule.bend as I
import ./ImageMeaning.bend as Y

# The two recursive programs run in different lexical environments.
# Keep the caller bindings arbitrary, and prove each execution against
# the same schedule as its independently extracted model.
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

def frame(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,env: G.Env) -> G.Env:
  G.Bind{N.image_id(),S.word(i),G.Bind{N.image_owner(),A.owner(xs,ys),env}}

def image(+depth: Nat,+links: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(A.emitted(depth,links),frame(xs,ys,i,env),p) ==
   I.value(I.run(S.schedule(depth,1n+links),xs,ys,D.At{i})) : S.Value}:
  %A.theorem(p,depth,links) :
    {_(A.owner(xs,ys),S.word(i),env) == I.value(I.run(S.schedule(depth,1n+links),xs,ys,D.At{i})) : S.Value}
  Y.induction(S.schedule(depth,1n+links),xs,ys,D.At{i})
