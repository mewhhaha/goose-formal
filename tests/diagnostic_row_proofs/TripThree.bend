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
import ./TripUp.bend as V
import ./TripPredecessors.bend as H
import ./TripInnerModel.bend as I
import ./TripCellSource.bend as C
import ./TripNumbers.bend as K
import ./TripCharge.bend as E
import ./TripChoose.bend as X

def code() -> W.Code:
  Q.select(Q.inner(),0n,48n)

def run(j:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(code(),U.stored(E.entry(j,ls),P.rows(g)),m)

def saved(i:Nat,+j:Nat,+ca:Nat,prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,ls:W.Locals) -> W.Locals:
  +cb = I.byte(ys,j)
  X.saved(i,j,ca,prior,cb,ys,g,C.fee(ca,cb),E.saved(ca,ys,j,ls,g))

def ready(+j:Nat,+ca:Nat,+ys:List<&2,Nat>,+g:D.Grid,+ls:W.Locals,+bank:W.Locals,
          ok:{B.live(ls) == B.live(bank) : W.Locals}) ->
  {R.before(E.saved(ca,ys,j,ls,g)) == R.record(1n+j,C.fee(ca,I.byte(ys,j)),I.byte(ys,j),bank) : W.Locals}:
  +cb = I.byte(ys,j)
  R.begin(1n+j,W.byte(ys,j),j,cb,ls,Nat.is_ne(ca,cb),H.prior(j,g),bank,ok)

def short(j:Nat,bank:W.Locals) -> W.Locals:
  W.SetAt{13n,W.Long{1n+j},B.live(bank)}

def retained(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+ls:W.Locals,+bank:W.Locals,
             ok:{B.live(ls) == B.live(bank) : W.Locals}) ->
  {R.short(saved(i,j,ca,prior,ys,g,ls)) == short(j,bank) : W.Locals}:
  +cb = I.byte(ys,j)
  +fee = C.fee(ca,cb)
  X.retained(i,j,ca,prior,cb,ys,g,fee,E.saved(ca,ys,j,ls,g),R.record(1n+j,fee,cb,bank),
    ready(j,ca,ys,g,ls,bank,ok))

def chosen(+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+ls:W.Locals) ->
  {W.get(saved(i,j,ca,prior,ys,g,ls),15n) == W.Long{C.cost(i,j,ca,prior,ys,g)} : W.Slot}:
  X.chosen(i,j,ca,prior,ys,g,E.saved(ca,ys,j,ls,g),{==})

def missing(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
            +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
            +state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals},
            no:{Nat.is_lt(j,S.count(ys)) == False{} : Bool}) ->
  {run(j,ls,g,m) == W.Trap{} : W.Flow}:
  +bank = B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)
  +rows = P.rows(g)
  J.step(E.code(),X.code(),U.stored(E.entry(j,ls),rows),m,W.Trap{},
    E.checked(ca,q,ys,j,ls,rows,m,B.read(ls,bank,28n,state),B.read(ls,bank,8n,state),B.read(ls,bank,27n,state),False{},no))

def outside(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
            +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
            state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals},
            valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},no:{Nat.is_lt(1n+j,65n) == False{} : Bool}) ->
  {run(j,ls,g,m) == W.Trap{} : W.Flow}:
  +a = U.stored(E.entry(j,ls),P.rows(g))
  +next = E.charged(ca,ys,j,ls)
  J.step(E.code(),X.code(),a,m,W.Trap{},
    Equal.trans(W.Flow,L.run(E.code(),a,m),V.fetch(1n+j,next,g,m),W.Trap{},
      E.complete(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state,valid),
      V.invalid(1n+j,next,g,m,K.closed(1n+j,no))))

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
             +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             +state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals},
             +valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},+fit:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {run(j,ls,g,m) == U.stored(saved(i,j,ca,prior,ys,g,ls),P.rows(g)) : W.Flow}:
  +bank = B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)
  +cb = I.byte(ys,j)
  +next = E.charged(ca,ys,j,ls)
  +first = E.saved(ca,ys,j,ls,g)
  +a = U.stored(E.entry(j,ls),P.rows(g))
  +b = U.stored(first,P.rows(g))
  +c = U.stored(saved(i,j,ca,prior,ys,g,ls),P.rows(g))
  Equal.trans(W.Flow,run(j,ls,g,m),L.run(X.code(),b,m),c,
    J.step(E.code(),X.code(),a,m,b,
      Equal.trans(W.Flow,L.run(E.code(),a,m),V.fetch(1n+j,next,g,m),b,
        E.complete(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state,valid),
        E.read(1n+j,next,g,m,p,xs,B.read(next,bank,0n,E.retained(ca,ys,j,ls,bank,state)),fit))),
    X.complete(p,xs,q,ys,limit,i,j,low,ca,prior,cb,C.fee(ca,cb),first,g,m,
      ready(j,ca,ys,g,ls,bank,state),{==},valid,I.back(j,65n,fit)))
