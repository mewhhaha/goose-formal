import Base
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as G
import ./PrefixCode.bend as C
import ./PrefixFlow.bend as V
import ./PrefixRoute.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeCode.bend as B
import ./SizeExecution.bend as E
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# The original ABI remains live even if earlier visits changed the table.
def result(d: Nat,n: Nat,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,m: Nat) -> D.Reply:
  D.run(S.schedule(d,n),S.Modulo{m},xs,ys,D.At{V.key(xs,j)},D.Class0{})

def size(+d: Nat,+n: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+base: W.Locals,+m: Nat,
         count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(V.invoke(B.linked(d,n),R.owner(a,xs),V.key(xs,j),base,ys,m)) == R.end(result(d,n,xs,ys,j,m)) : W.Flow}:
  %B.schedule(d,n) :
    {R.finish(V.invoke(_,R.owner(a,xs),V.key(xs,j),base,ys,m)) == R.end(result(d,n,xs,ys,j,m)) : W.Flow}
  E.induction(S.schedule(d,n),True{},a,xs,m,G.schedule(d,n))(ys,V.key(xs,j),False{},W.shared(base),count)

# Conditional on the reached boolean child calls only. The proof above
# discharges the size call for the current table, including its writes.
def step(+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +j: Nat,+ls: W.Locals,+m: Nat,+h: X.Reply,+u: X.Reply,
         count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot},
         +alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
         calls: Q.Checks(a,xs,j,ls,C.image(d,n),C.child(d,n,depth,visits),m,result(d,n,xs,ys,j,m),h,u)) ->
  {F.path(W.exec(W.rewind(C.linked(d,n,depth,visits),W.End{}),R.start(ls,ys),m)) ==
    Q.expected(a,xs,ys,j,ls,result(d,n,xs,ys,j,m),h,u) : W.Flow}:
  Q.execute(a,xs,ys,j,ls,B.linked(d,n),C.image(d,n),C.child(d,n,depth,visits),m,result(d,n,xs,ys,j,m),h,u,
    owner,cursor,alias,size(d,n,a,xs,ys,j,V.ready(R.owner(a,xs),j,ls),m,count),calls)

def compose(+x: W.Code,+y: W.Code,+z: W.Code,+tail: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(W.rewind(C.body(x,y,z),tail),f,m) == W.exec(tail,W.exec(C.one(x,y,z),f,m),m) : W.Flow}:
  J.compose(J.prefix(C.one(x,y,z)),tail,f,m)

# One pass may leave the function's field walk early. Unrolling
# subsequent visits propagates that jump, including its updated table.
def iteration(+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+tail: W.Code,+a: R.ABI,
              +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +j: Nat,+ls: W.Locals,+m: Nat,+h: X.Reply,+u: X.Reply,
              count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
              owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
              cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot},
              alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
              calls: Q.Checks(a,xs,j,ls,C.image(d,n),C.child(d,n,depth,visits),m,result(d,n,xs,ys,j,m),h,u)) ->
  {F.path(W.exec(W.rewind(C.linked(d,n,depth,visits),tail),R.start(ls,ys),m)) ==
    F.path(W.exec(tail,Q.expected(a,xs,ys,j,ls,result(d,n,xs,ys,j,m),h,u),m)) : W.Flow}:
  +body = C.linked(d,n,depth,visits)
  +entry = R.start(ls,ys)
  +head = W.exec(W.rewind(body,W.End{}),entry,m)
  +out = Q.expected(a,xs,ys,j,ls,result(d,n,xs,ys,j,m),h,u)
  +goal = F.path(W.exec(tail,out,m))
  %Equal.sym(W.Flow,W.exec(W.rewind(body,tail),entry,m),W.exec(tail,head,m),
    compose(B.linked(d,n),C.image(d,n),C.child(d,n,depth,visits),tail,entry,m)) : {F.path(_) == goal : W.Flow}
  F.exec(tail,head,m,out,step(d,n,depth,visits,a,xs,ys,j,ls,m,h,u,count,owner,cursor,alias,calls))
