import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./TripLoad.bend as L
import ./TripCopy.bend as P
import ./TripJoin.bend as J
import ./TripFee.bend as H
import ./TripBank.bend as B
import ./TripRetain.bend as R
import ./TripUp.bend as V
import ./TripInnerModel.bend as I

# The byte read runs before the first scratch read. Either bound may
# fail on an unrestricted modular input. Neither failure runs a store.
def code() -> W.Code:
  Q.select(Q.inner(),0n,45n)

def entry(j:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{13n,W.Long{1n+j},ls}

def charged(ca:Nat,+ys:List<&2,Nat>,+j:Nat,ls:W.Locals) -> W.Locals:
  H.charged(ca,I.byte(ys,j),W.byte(ys,j),j,entry(j,ls))

def first(+ca:Nat,+q:Nat,+ys:List<&2,Nat>,+j:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
          current:{W.get(ls,28n) == W.Small{ca} : W.Slot},
          len:{W.get(ls,8n) == W.Long{S.count(ys)} : W.Slot},
          ptr:{W.get(ls,27n) == W.Pointer{q,ys} : W.Slot}) ->
  {L.run(H.body(),U.stored(entry(j,ls),rows),m) == H.same(ca,ys,j,entry(j,ls),rows) : W.Flow}:
  +old = entry(j,ls)
  %Cells.predecessor(Rows.Prev{},j) :
    {L.run(H.body(),U.stored(old,rows),m) == H.same(ca,ys,_,old,rows) : W.Flow}
  H.complete(ca,q,ys,1n+j,old,rows,m,current,{==},len,ptr)

def checked(+ca:Nat,+q:Nat,+ys:List<&2,Nat>,+j:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
            current:{W.get(ls,28n) == W.Small{ca} : W.Slot},
            len:{W.get(ls,8n) == W.Long{S.count(ys)} : W.Slot},
            ptr:{W.get(ls,27n) == W.Pointer{q,ys} : W.Slot},
            +valid:Bool,ok:{Nat.is_lt(j,S.count(ys)) == valid : Bool}) ->
  {L.run(code(),U.stored(entry(j,ls),rows),m) ==
   L.run(Q.up(),Bool.pick(W.Flow,valid,U.stored(charged(ca,ys,j,ls),rows),W.Trap{}),m) : W.Flow}:
  %ok :
    {L.run(code(),U.stored(entry(j,ls),rows),m) ==
     L.run(Q.up(),Bool.pick(W.Flow,_,U.stored(charged(ca,ys,j,ls),rows),W.Trap{}),m) : W.Flow}
  J.step(H.body(),Q.up(),U.stored(entry(j,ls),rows),m,H.same(ca,ys,j,entry(j,ls),rows),
    first(ca,q,ys,j,ls,rows,m,current,len,ptr))

def kept(+j:Nat,+x:Nat,+cb:Nat,+ls:W.Locals,flag:Bool) ->
  {W.get(H.applied(flag,R.local(1n+j,x,j,cb,ls)),13n) == W.Long{1n+j} : W.Slot}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def retained(+ca:Nat,+ys:List<&2,Nat>,+j:Nat,+ls:W.Locals,+ref:W.Locals,
             ok:{B.live(ls) == B.live(ref) : W.Locals}) ->
  {B.live(charged(ca,ys,j,ls)) == B.live(ref) : W.Locals}:
  +cb = I.byte(ys,j)
  +local = R.local(1n+j,W.byte(ys,j),j,cb,ls)
  Equal.trans(W.Locals,B.live(charged(ca,ys,j,ls)),B.live(ls),B.live(ref),
    H.preserved(local,Nat.is_ne(ca,cb)),ok)

def fetch(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
          base:{W.get(ls,24n) == W.Frame{520n} : W.Slot},key:{W.get(ls,13n) == W.Long{j} : W.Slot}) ->
  {L.run(Q.up(),U.stored(ls,P.rows(g)),m) == V.fetch(j,ls,g,m) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: V.shape(j,ls,D.Rows{a,b,c,x,y,z},m,base,key)

def updated(j:Nat,ls:W.Locals,g:D.Grid) -> W.Locals:
  V.applied(V.cost(j,g),ls)

def read(+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
         input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot},
         fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {V.fetch(j,ls,g,m) == U.stored(updated(j,ls,g),P.rows(g)) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: V.valid(j,ls,D.Rows{a,b,c,x,y,z},m,p,xs,input,fit)

def saved(ca:Nat,ys:List<&2,Nat>,+j:Nat,ls:W.Locals,g:D.Grid) -> W.Locals:
  updated(1n+j,charged(ca,ys,j,ls),g)

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
             +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             +state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals},
             valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool}) ->
  {L.run(code(),U.stored(entry(j,ls),P.rows(g)),m) == V.fetch(1n+j,charged(ca,ys,j,ls),g,m) : W.Flow}:
  +bank = B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)
  +rows = P.rows(g)
  +next = charged(ca,ys,j,ls)
  +cb = I.byte(ys,j)
  Equal.trans(W.Flow,L.run(code(),U.stored(entry(j,ls),rows),m),L.run(Q.up(),U.stored(next,rows),m),
    V.fetch(1n+j,next,g,m),
    checked(ca,q,ys,j,ls,rows,m,B.read(ls,bank,28n,state),B.read(ls,bank,8n,state),B.read(ls,bank,27n,state),True{},valid),
    fetch(1n+j,next,g,m,B.read(next,bank,24n,retained(ca,ys,j,ls,bank,state)),
      kept(j,W.byte(ys,j),cb,ls,Nat.is_ne(ca,cb))))
