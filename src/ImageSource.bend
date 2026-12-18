import Base
import ./ImageMeaning.bend as X
import ./ImageRule.bend as A
import ./ImageAgreement.bend as P
import ./SizeClass.bend as R
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M

def agree(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.search0(S.schedule(1n+S.rows(ys),1n+(1n+S.rows(xs))),P.owner(xs,ys),S.word(i)) ==
   G.eval(C.tree(),C.inputs(xs,ys,i),p) : S.Value}:
  +r = P.owner(xs,ys)
  +d = S.visits(S.member(r,5n))
  +n = S.visits(S.member(r,4n))
  %P.theorem(p,d,n) :
    {P.lower(d,n,r,S.word(i),G.EmptyEnv{}) == _(r,S.word(i),G.EmptyEnv{}) : S.Value}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})) : Maybe<&2,Bool>}:
  %agree(S.Exact{},xs,ys,i) : {M.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == A.value(A.result(xs,ys,i)) : S.Value}:
  %agree(p,xs,ys,i) : {_ == A.value(A.result(xs,ys,i)) : S.Value}
  X.induction(A.plan(xs,ys),xs,ys,R.At{i})

def recover(+r: Maybe<&2,Bool>) ->
  {S.predicate(A.value(r)) == r : Maybe<&2,Bool>}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == A.result(xs,ys,i) : Maybe<&2,Bool>}:
  +r = A.result(xs,ys,i)
  %Equal.sym(S.Value,M.search0(A.plan(xs,ys),P.owner(xs,ys),S.word(i)),A.value(r),
    X.induction(A.plan(xs,ys),xs,ys,R.At{i})) : {S.predicate(_) == r : Maybe<&2,Bool>}
  recover(r)
