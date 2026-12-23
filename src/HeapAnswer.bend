import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./NestModel.bend as N
import ./HeapSpec.bend as L
import ./HeapModel.bend as T
import ./HeapSource.bend as Q

# Every root the source can start from, under either reading of overflow.
def agrees(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +p: S.Policy) ->
  {G.execute(Q.tree(n,1n+S.rows(xs)),C.inputs(xs,i,x,d),p) ==
   N.value(L.find(S.schedule(n,2n+S.rows(xs)),p,xs,S.bits64(i),S.bits64(x),S.bits64(d),L.Enter{})) : S.Value}:
  %T.find(S.schedule(n,2n+S.rows(xs)),p,S.EmptyRecord{},xs,S.bits64(i),S.bits64(x),S.bits64(d),S.Fault{},S.Fault{},L.Enter{}) :
    {G.execute(Q.tree(n,1n+S.rows(xs)),C.inputs(xs,i,x,d),p) == _ : S.Value}
  %Q.agrees(n,0n,1n+S.rows(xs),C.inputs(xs,i,x,d),p) : {G.execute(Q.tree(n,1n+S.rows(xs)),C.inputs(xs,i,x,d),p) == _ : S.Value}
  %Q.schedule(n,1n+S.rows(xs)) : {G.execute(_,C.inputs(xs,i,x,d),p) == G.execute(Q.code(S.schedule(n,2n+S.rows(xs))),C.inputs(xs,i,x,d),p) : S.Value}
  {==}

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,i,x,d),p) == N.value(L.result(p,xs,i,x,d)) : S.Value}:
  agrees(S.paced(S.rows(xs),26n),xs,i,x,d,p)

def answered(r: Maybe<&2,Bool>) -> {S.predicate(N.value(r)) == r : Maybe<&2,Bool>}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def exact(+xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat) ->
  {M.run(xs,i,x,d) == L.result(S.Exact{},xs,i,x,d) : Maybe<&2,Bool>}:
  +env = C.inputs(xs,i,x,d)
  +answer = L.result(S.Exact{},xs,i,x,d)
  +plan = S.schedule(S.paced(1n+S.rows(xs),26n),2n+S.rows(xs))
  %answered(answer) : {M.run(xs,i,x,d) == _ : Maybe<&2,Bool>}
  %T.find(plan,S.Exact{},S.EmptyRecord{},xs,S.bits64(i),S.bits64(x),S.bits64(d),S.Fault{},S.Fault{},L.Enter{}) :
    {M.run(xs,i,x,d) == S.predicate(_) : Maybe<&2,Bool>}
  %Q.model(plan,env) : {M.run(xs,i,x,d) == S.predicate(_) : Maybe<&2,Bool>}
  {==}
