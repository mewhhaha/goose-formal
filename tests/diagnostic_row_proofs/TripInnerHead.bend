import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripFlow.bend as Flow
import ./TripCopy.bend as P
import ./TripBank.bend as B
import ./TripRetain.bend as R
import ./TripCellSource.bend as X
import ./TripCharge.bend as E
import ./TripThree.bend as T
import ./TripAfter.bend as A
import ./TripCell.bend as C

def run(ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(Q.inner_loop(),U.stored(ls,P.rows(g)),m)

def exit(ls:W.Locals,g:D.Grid) -> W.Flow:
  W.Jump{1n,ls,U.live(P.rows(g))}

def body(j:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  W.looped_within(Q.inner(),U.stored(E.entry(j,ls),P.rows(g)),m,3120n)

def work(j:Nat,ls:W.Locals,g:D.Grid,+m:Nat) -> W.Flow:
  L.run(A.tail(),W.leave(body(j,ls,g,m)),m)

def stop(j:Nat,ys:List<&2,Nat>) -> Bool:
  Cmp.is_ge(Z.compare(1n+j,B.cols(ys)))

def ready(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,i:Nat,j:Nat,low:Nat,
          ca:Nat,prior:Nat,ls:W.Locals) -> W.Locals:
  B.seen(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior),ls)

def header(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
           +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {run(ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m) ==
   Bool.pick(W.Flow,stop(j,ys),exit(ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g),
     work(j,ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m)) : W.Flow}:
  {==}

def failed(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
           bad:{T.run(j,ls,g,m) == W.Trap{} : W.Flow}) ->
  {work(j,ls,g,m) == W.Trap{} : W.Flow}:
  +raw = body(j,ls,g,m)
  Flow.exec(~W.round_start,10n,3120n,A.tail(),W.leave(raw),m,W.Trap{},
    F.leave(raw,W.Trap{},C.rejected(j,ls,g,m,bad)))

def lower(j:Nat,v:Nat,low:Nat,bank:W.Locals) -> W.Locals:
  B.advance(2n+j,R.least(low,v),B.live(bank))

def saved(+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,ls:W.Locals) -> W.Locals:
  A.step(1n+j,C.saved(i,j,low,ca,prior,ys,g,ls))

def jump(+i:Nat,+j:Nat,low:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,ls:W.Locals) -> W.Flow:
  W.Jump{0n,saved(i,j,low,ca,prior,ys,g,ls),U.live(P.rows(C.updated(i,j,ca,prior,ys,g)))}

def retained(+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+ls:W.Locals,+bank:W.Locals,
             ok:{B.live(ls) == B.live(bank) : W.Locals},get:{W.get(bank,10n) == W.Long{low} : W.Slot}) ->
  {B.live(saved(i,j,low,ca,prior,ys,g,ls)) == B.live(lower(j,X.cost(i,j,ca,prior,ys,g),low,bank)) : W.Locals}:
  A.advanced(1n+j,X.cost(i,j,ca,prior,ys,g),low,C.saved(i,j,low,ca,prior,ys,g,ls),bank,
    C.retained(i,j,low,ca,prior,ys,g,ls,bank,ok,get))

def finish(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
           +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
           +state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals},
           valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},+fit:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {work(j,ls,g,m) == jump(i,j,low,ca,prior,ys,g,ls) : W.Flow}:
  +bank = B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)
  +ref = A.lowered(X.cost(i,j,ca,prior,ys,g),low,bank)
  +next = C.saved(i,j,low,ca,prior,ys,g,ls)
  +rows = P.rows(C.updated(i,j,ca,prior,ys,g))
  +ok = C.retained(i,j,low,ca,prior,ys,g,ls,bank,state,{==})
  +raw = body(j,ls,g,m)
  +out = U.stored(next,rows)
  Equal.trans(W.Flow,work(j,ls,g,m),L.run(A.tail(),out,m),jump(i,j,low,ca,prior,ys,g,ls),
    Flow.exec(~W.round_start,10n,3120n,A.tail(),W.leave(raw),m,out,
      F.leave(raw,out,C.complete(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state,valid,fit))),
    A.finish(1n+j,next,rows,m,p,xs,B.read(next,ref,11n,ok),B.read(next,ref,0n,ok),fit))

def refresh(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
            +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,
            state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals}) ->
  {W.new_round(32n,saved(i,j,low,ca,prior,ys,g,ls)) ==
   ready(p,xs,q,ys,limit,i,1n+j,R.least(low,X.cost(i,j,ca,prior,ys,g)),ca,prior,saved(i,j,low,ca,prior,ys,g,ls)) : W.Locals}:
  +bank = B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)
  +minimum = R.least(low,X.cost(i,j,ca,prior,ys,g))
  B.reset(saved(i,j,low,ca,prior,ys,g,ls),B.cell(p,xs,q,ys,limit,i,2n+j,minimum,ca,prior),
    retained(i,j,low,ca,prior,ys,g,ls,bank,state,{==}))
