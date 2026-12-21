import Base
import ./SizeMeaning.bend as X
import ./FieldAgreement.bend as F
import ./LayoutSchedule.bend as J
import ./SizeFrame.bend as T
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./QueryAgreement.bend as Q
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +r = S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))
  +depth = S.visits(S.member(r,5n))
  +links = S.visits(S.member(r,4n))
  F.use(S.schedule(depth,links),Q.tree(depth,links),Q.theorem(depth,links),r,S.word64(i),G.EmptyEnv{})

# Check preparation separately so stripping the outer block does not
# require normalizing a complete query on symbolic input tables.
def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.prepare(C.tree(),C.inputs(xs,ys,i)) ==
    G.Block{Q.tree(1n+S.rows(ys),1n+S.rows(xs))} : G.Expr}:
  {==}

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == D.result(p,xs,ys,S.bits64(i)) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +s = S.schedule(depth,links)
  %Equal.sym(G.Expr,G.prepare(C.tree(),C.inputs(xs,ys,i)),G.Block{Q.tree(depth,links)},prepared(xs,ys,i)) :
    {G.execute(_,C.inputs(xs,ys,i),p) == D.result(p,xs,ys,S.bits64(i)) : S.Value}
  %P.source(depth,links) :
    {G.execute(_,C.inputs(xs,ys,i),p) == D.result(p,xs,ys,S.bits64(i)) : S.Value}
  X.induction(s,True{},p,xs,J.schedule(depth,links))(ys,S.bits64(i),G.EmptyEnv{})

def exact(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == D.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  Equal.trans(S.Value,M.run(xs,ys,i),G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),
    D.result(S.Exact{},xs,ys,S.bits64(i)),translation(xs,ys,i),source(S.Exact{},xs,ys,i))

# Project the actual source result. Stores may materialize implicit
# trailing zeros, so compare cells and the row count, not row lengths.
def observed(q: T.Probe,old: Nat,v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Pair{S.Word{n},S.Field{4n,S.Table{xs},S.Field{5n,S.Table{ys},S.EmptyRecord{}}}}}:
      {T.read(q,ys) == old : Nat}
    case _: Empty

def observe(+q: T.Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+r: D.Reply,ok: T.Held(q,old,r)) ->
  observed(q,old,D.value(xs,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{c,ys}: ok

def frame(+q: T.Probe,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          stable: {T.stable(q) == True{} : Bool}) ->
  observed(q,T.read(q,ys),M.run(xs,ys,i)):
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +k : D.Cursor = D.At{S.bits64(i)}
  +r = D.run(s,S.Exact{},xs,ys,k,D.Class0{})
  %Equal.sym(S.Value,M.run(xs,ys,i),D.value(xs,r),exact(xs,ys,i)) :
    observed(q,T.read(q,ys),_)
  observe(q,T.read(q,ys),xs,r,T.frame(s,q,S.Exact{},xs,ys,k,D.Class0{},stable))
