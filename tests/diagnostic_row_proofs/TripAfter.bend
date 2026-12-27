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
import ./TripSave.bend as A
import ./TripBest.bend as Z
import ./TripPrice.bend as Price
import ./TripNumbers.bend as N

def code() -> W.Code:
  Q.select(Q.inner(),48n,17n)

def saved(j:Nat,+v:Nat,low:Nat,ls:W.Locals) -> W.Locals:
  Z.updated(v,low,A.saved(j,v,ls))

def complete(+j:Nat,+v:Nat,+low:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             ptr:{W.get(ls,25n) == W.Frame{1040n} : W.Slot},
             key:{W.get(ls,13n) == W.Long{j} : W.Slot},+term:{W.get(ls,15n) == W.Long{v} : W.Slot},
             prior:{W.get(ls,10n) == W.Long{low} : W.Slot},fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(code(),U.stored(ls,P.rows(g)),m) == U.stored(saved(j,v,low,ls),P.rows(C.updated(g,j,v))) : W.Flow}:
  +rows = P.rows(C.updated(g,j,v))
  +a = U.stored(ls,P.rows(g))
  +b = U.stored(A.saved(j,v,ls),rows)
  +end = U.stored(saved(j,v,low,ls),rows)
  Equal.trans(W.Flow,L.run(code(),a,m),L.run(Q.minimum(),b,m),end,
    J.step(Q.save(),Q.minimum(),a,m,b,A.complete(j,v,ls,g,m,ptr,key,term,fit)),
    Z.complete(v,low,A.saved(j,v,ls),rows,m,term,prior))

def lowered(v:Nat,low:Nat,bank:W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{R.least(low,v)},B.live(bank)}

def retained(+j:Nat,+v:Nat,+low:Nat,+ls:W.Locals,+bank:W.Locals,
             ok:{B.live(ls) == B.live(bank) : W.Locals},get:{W.get(bank,10n) == W.Long{low} : W.Slot}) ->
  {B.live(saved(j,v,low,ls)) == B.live(lowered(v,low,bank)) : W.Locals}:
  Z.settled(A.saved(j,v,ls),bank,v,low,Price.keep(v,low),ok,get)

def tail() -> W.Code:
  Q.select(Q.inner_loop(),7n,5n)

def at(n:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(Q.select(tail(),n,5n),f,m)

def step(j:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{11n,W.Long{1n+j},ls}

def jump(j:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  W.Jump{0n,step(j,ls),U.live(rows)}

def finish(+j:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
           key:{W.get(ls,11n) == W.Long{j} : W.Slot},
           input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot},
           fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(tail(),U.stored(ls,rows),m) == jump(j,ls,rows) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,11n),W.Long{j},key) :
    {at(1n,W.push(_,ls,W.EmptyStack{},U.live(rows)),m) == jump(j,ls,rows) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),W.DirectSlice{p,S.count(xs),xs},input) :
    {at(3n,W.add64(j,1n,_,ls,W.EmptyStack{},U.live(rows)),m) == jump(j,ls,rows) : W.Flow}
  %N.increment(j,fit) :
    {at(3n,U.loaded(S.sum(64n,j,1n),ls,rows),m) == W.Jump{0n,W.SetAt{11n,W.Long{_},ls},U.live(rows)} : W.Flow}
  {==}

def advanced(+j:Nat,+v:Nat,+low:Nat,+ls:W.Locals,+bank:W.Locals,
             eq:{B.live(ls) == B.live(lowered(v,low,bank)) : W.Locals}) ->
  {B.live(step(j,ls)) == B.live(B.advance(1n+j,R.least(low,v),B.live(bank))) : W.Locals}:
  %eq : {B.live(step(j,ls)) == B.live(step(j,_)) : W.Locals}
  {==}
