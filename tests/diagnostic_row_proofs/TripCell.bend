import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripCopy.bend as P
import ./TripJoin.bend as J
import ./TripBank.bend as B
import ./TripRetain.bend as R
import ./TripPending.bend as C
import ./TripCellSource.bend as X
import ./TripCharge.bend as E
import ./TripThree.bend as T
import ./TripAfter.bend as A

# A cell runs from the first byte load through the conditional update
# of the row minimum. The loop head has already copied 11 into 13.
def run(j:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(Q.inner(),U.stored(E.entry(j,ls),P.rows(g)),m)

def rejected(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,eq:{T.run(j,ls,g,m) == W.Trap{} : W.Flow}) ->
  {run(j,ls,g,m) == W.Trap{} : W.Flow}:
  J.step(T.code(),A.code(),U.stored(E.entry(j,ls),P.rows(g)),m,W.Trap{},eq)

def updated(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid) -> D.Grid:
  C.updated(g,1n+j,X.cost(i,j,ca,prior,ys,g))

def saved(+i:Nat,+j:Nat,low:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,ls:W.Locals) -> W.Locals:
  A.saved(1n+j,X.cost(i,j,ca,prior,ys,g),low,T.saved(i,j,ca,prior,ys,g,ls))

def retained(+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+ls:W.Locals,+bank:W.Locals,
             ok:{B.live(ls) == B.live(bank) : W.Locals},get:{W.get(bank,10n) == W.Long{low} : W.Slot}) ->
  {B.live(saved(i,j,low,ca,prior,ys,g,ls)) == B.live(A.lowered(X.cost(i,j,ca,prior,ys,g),low,bank)) : W.Locals}:
  +next = T.saved(i,j,ca,prior,ys,g,ls)
  A.retained(1n+j,X.cost(i,j,ca,prior,ys,g),low,next,bank,
    R.restore(next,T.short(j,bank),T.retained(i,j,ca,prior,ys,g,ls,bank,ok)),get)

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
             +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             +state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals},
             valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},+fit:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {run(j,ls,g,m) == U.stored(saved(i,j,low,ca,prior,ys,g,ls),P.rows(updated(i,j,ca,prior,ys,g))) : W.Flow}:
  +bank = B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)
  +ref = T.short(j,bank)
  +next = T.saved(i,j,ca,prior,ys,g,ls)
  +ok = T.retained(i,j,ca,prior,ys,g,ls,bank,state)
  +a = U.stored(E.entry(j,ls),P.rows(g))
  +b = U.stored(next,P.rows(g))
  +c = U.stored(saved(i,j,low,ca,prior,ys,g,ls),P.rows(updated(i,j,ca,prior,ys,g)))
  Equal.trans(W.Flow,run(j,ls,g,m),L.run(A.code(),b,m),c,
    J.step(T.code(),A.code(),a,m,b,
      T.complete(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state,valid,fit)),
    A.complete(1n+j,X.cost(i,j,ca,prior,ys,g),low,next,g,m,
      R.required(next,ref,25n,ok),R.required(next,ref,13n,ok),T.chosen(i,j,ca,prior,ys,g,ls),R.required(next,ref,10n,ok),fit))
