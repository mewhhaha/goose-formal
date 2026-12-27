import Base
import ./DiagnosticLoad.bend as Rows
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripGate.bend as G
import ./TripCross.bend as X
import ./TripOlder.bend as O
import ./TripCopy.bend as P
import ./TripOptions.bend as T
import ./TripMinimum.bend as M
import ./TripAttempt.bend as A
import ./TripRetain.bend as R
import ./TripInnerModel.bend as I
import ./TripPredecessors.bend as H
import ./TripCellSource.bend as C

def code() -> W.Code:
  Q.select(Q.inner(),47n,1n)

def pick(height:Bool,same:Bool,+ys:List<&2,Nat>,+k:Nat,g:D.Grid,best:Nat,+ls:W.Locals) -> W.Locals:
  +older = O.saved(ys,k,ls)
  Bool.pick(W.Locals,height,Bool.pick(W.Locals,same,A.changed(k,g,best,older),older),ls)

def saved(i:Nat,j:Nat,ca:Nat,prior:Nat,cb:Nat,+ys:List<&2,Nat>,g:D.Grid,best:Nat,ls:W.Locals) -> W.Locals:
  match j:
    case 0n: ls
    case 1n++k: pick(X.dimensions(i,2n+k),O.matches(ca,prior,cb,ys,k),ys,k,g,best,ls)

def leave(+height:Bool,+same:Bool,+ys:List<&2,Nat>,+k:Nat,+g:D.Grid,+best:Nat,+ls:W.Locals) ->
  {F.path(W.leave(A.outcome(height,same,ys,k,g,best,ls))) ==
   U.stored(pick(height,same,ys,k,g,best,ls),P.rows(g)) : W.Flow}:
  match height same:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def retained(+height:Bool,+same:Bool,+ys:List<&2,Nat>,+k:Nat,+g:D.Grid,+best:Nat,+ls:W.Locals,+ref:W.Locals,
             ok:{R.short(ls) == ref : W.Locals}) ->
  {R.short(pick(height,same,ys,k,g,best,ls)) == ref : W.Locals}:
  match height same:
    case False{} _: ok
    case True{} False{}: ok
    case True{} True{}: R.retained(Rows.Prev2{},k,O.saved(ys,k,ls),A.cost(k,g),best,ref,ok)

def amount(+height:Bool,+same:Bool,+ys:List<&2,Nat>,+k:Nat,+g:D.Grid,+best:Nat,+ls:W.Locals,
           term:{W.get(ls,15n) == W.Long{best} : W.Slot}) ->
  {W.get(pick(height,same,ys,k,g,best,ls),15n) ==
   W.Long{T.swapped(g,k,best,Bool.pick(Bool,height,same,False{}))} : W.Slot}:
  match height same:
    case False{} _: term
    case True{} False{}: term
    case True{} True{}: R.value(Rows.Prev2{},k,O.saved(ys,k,ls),A.cost(k,g),best,term)

def preserved(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,+g:D.Grid,+best:Nat,+ls:W.Locals,+ref:W.Locals,
              ok:{R.short(ls) == ref : W.Locals}) ->
  {R.short(saved(i,j,ca,prior,cb,ys,g,best,ls)) == ref : W.Locals}:
  match j:
    case 0n: ok
    case 1n++k: retained(X.dimensions(i,2n+k),O.matches(ca,prior,cb,ys,k),ys,k,g,best,ls,ref,ok)

def choice(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,+g:D.Grid,+best:Nat,+ls:W.Locals,
           term:{W.get(ls,15n) == W.Long{best} : W.Slot}) ->
  {W.get(saved(i,j,ca,prior,cb,ys,g,best,ls),15n) == W.Long{C.selected(i,j,ca,prior,cb,ys,g,best)} : W.Slot}:
  match j:
    case 0n: term
    case 1n++k: amount(X.dimensions(i,2n+k),O.matches(ca,prior,cb,ys,k),ys,k,g,best,ls,term)

def block(+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+out:W.Flow,
          ok:{L.run(Q.transpose(),U.stored(ls,rows),m) == out : W.Flow}) ->
  {L.run(code(),U.stored(ls,rows),m) == F.path(W.leave(out)) : W.Flow}:
  M.leave(W.looped_within(Q.transpose(),U.stored(ls,rows),m,3120n),out,m,ok)

def first(+i:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
          index:{W.get(ls,9n) == W.Long{i} : W.Slot},
          col:{W.get(ls,13n) == W.Long{1n} : W.Slot}) ->
  {L.run(code(),U.stored(ls,rows),m) == U.stored(ls,rows) : W.Flow}:
  +raw = L.run(Q.transpose(),U.stored(ls,rows),m)
  +gate = L.run(A.attempt(),G.gate(X.dimensions(i,1n),ls,rows),m)
  +done = G.stop(ls,rows)
  +eq : {raw == done : W.Flow} =
    %Equal.sym(W.Flow,raw,gate,A.initial(i,1n,ls,rows,m,index,col)) : {_ == done : W.Flow}
    %Equal.sym(Bool,X.dimensions(i,1n),False{},G.short(Cmp.is_le(Z.compare(i,1n)))) :
      {L.run(A.attempt(),G.gate(_,ls,rows),m) == done : W.Flow}
    {==}
  block(ls,rows,m,done,eq)

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
             +ca:Nat,+prior:Nat,+cb:Nat,+price:Nat,+ls:W.Locals,+g:D.Grid,+best:Nat,+m:Nat,
             +ref:{R.before(ls) == H.reference(p,xs,q,ys,limit,i,j,low,ca,prior,cb,price) : W.Locals},
             term:{W.get(ls,15n) == W.Long{best} : W.Slot},
             valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(code(),U.stored(ls,P.rows(g)),m) == U.stored(saved(i,j,ca,prior,cb,ys,g,best,ls),P.rows(g)) : W.Flow}:
  match j:
    case 0n:
      +bank = H.reference(p,xs,q,ys,limit,i,0n,low,ca,prior,cb,price)
      first(i,ls,P.rows(g),m,R.read(ls,bank,9n,ref),R.read(ls,bank,13n,ref))
    case 1n++k:
      +height = X.dimensions(i,2n+k)
      +same = O.matches(ca,prior,cb,ys,k)
      +out = A.outcome(height,same,ys,k,g,best,ls)
      +f = U.stored(ls,P.rows(g))
      +goal = U.stored(pick(height,same,ys,k,g,best,ls),P.rows(g))
      Equal.trans(W.Flow,L.run(code(),f,m),F.path(W.leave(out)),goal,
        block(ls,P.rows(g),m,out,
          A.complete(p,xs,q,ys,limit,i,k,low,ca,prior,cb,price,ls,g,best,m,ref,term,
            I.back(k,S.count(ys),valid),I.back(k,65n,fit))),
        leave(height,same,ys,k,g,best,ls))
