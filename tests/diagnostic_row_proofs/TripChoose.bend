import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripCopy.bend as P
import ./TripJoin.bend as J
import ./TripRetain.bend as R
import ./TripPredecessors.bend as H
import ./TripInnerModel.bend as I
import ./TripCellSource.bend as C
import ./TripSwap.bend as X

# All three conditional updates start with the deletion candidate.
# The resulting local 15 contains the modular model's selected value.
def code() -> W.Code:
  Q.select(Q.inner(),45n,3n)

def saved(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,+g:D.Grid,+fee:Nat,ls:W.Locals) -> W.Locals:
  X.saved(i,j,ca,prior,cb,ys,g,H.third(j,g,fee),H.steps(j,g,fee,ls))

def retained(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,+g:D.Grid,+fee:Nat,+ls:W.Locals,+ref:W.Locals,
             ok:{R.before(ls) == ref : W.Locals}) ->
  {R.short(saved(i,j,ca,prior,cb,ys,g,fee,ls)) == R.short(ref) : W.Locals}:
  +next = H.steps(j,g,fee,ls)
  X.preserved(i,j,ca,prior,cb,ys,g,H.third(j,g,fee),next,R.short(ref),
    R.forget(next,ref,H.saved(j,g,fee,ls,ref,ok)))

def chosen(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+ls:W.Locals,
           term:{W.get(ls,15n) == W.Long{H.prior(j,g)} : W.Slot}) ->
  {W.get(saved(i,j,ca,prior,I.byte(ys,j),ys,g,C.fee(ca,I.byte(ys,j)),ls),15n) ==
   W.Long{C.cost(i,j,ca,prior,ys,g)} : W.Slot}:
  +cb = I.byte(ys,j)
  +fee = C.fee(ca,cb)
  X.choice(i,j,ca,prior,cb,ys,g,H.third(j,g,fee),H.steps(j,g,fee,ls),H.price(j,g,fee,ls,term))

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
             +ca:Nat,+prior:Nat,+cb:Nat,+fee:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             +ok:{R.before(ls) == H.reference(p,xs,q,ys,limit,i,j,low,ca,prior,cb,fee) : W.Locals},
             +term:{W.get(ls,15n) == W.Long{H.prior(j,g)} : W.Slot},
             valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},+fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(code(),U.stored(ls,P.rows(g)),m) == U.stored(saved(i,j,ca,prior,cb,ys,g,fee,ls),P.rows(g)) : W.Flow}:
  +ref = H.reference(p,xs,q,ys,limit,i,j,low,ca,prior,cb,fee)
  +next = H.steps(j,g,fee,ls)
  +a = U.stored(ls,P.rows(g))
  +b = U.stored(next,P.rows(g))
  +c = U.stored(saved(i,j,ca,prior,cb,ys,g,fee,ls),P.rows(g))
  Equal.trans(W.Flow,L.run(code(),a,m),L.run(X.code(),b,m),c,
    J.step(H.both(),X.code(),a,m,b,
      H.complete(p,xs,q,ys,limit,i,j,low,ca,prior,cb,fee,ls,g,m,ok,term,fit)),
    X.complete(p,xs,q,ys,limit,i,j,low,ca,prior,cb,fee,next,g,H.third(j,g,fee),m,
      H.saved(j,g,fee,ls,ref,ok),H.price(j,g,fee,ls,term),valid,fit))
