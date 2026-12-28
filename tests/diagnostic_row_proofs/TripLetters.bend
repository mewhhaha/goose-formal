import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticByte.bend as R
import ./DiagnosticFold.bend as D
import ./TripLower.bend as L
import ./TripRead.bend as T
import ./TripPrior.bend as P
import ./TripJoin.bend as J
import ./TripPair.bend as K
import ./TripFlow.bend as H

def flow(read:K.Letters,rows:W.WordSpans) -> W.Flow:
  match read:
    case K.Invalid{}: W.Trap{}
    case K.LettersAt{a,b,ls}: P.active(ls,rows)

def first(i:Nat) -> Nat:
  T.sub(R.CurrentA{},i)

def second(i:Nat) -> Nat:
  T.sub(R.PriorA{},i)

def prefix(+x:Nat,+j:Nat,ls:W.Locals) -> W.Locals:
  L.locals(R.CurrentA{},x,T.saved(R.CurrentA{},j,ls))

def tagged(+ca:Nat,ls:W.Locals) -> W.Locals:
  P.tagged(ca,W.SetAt{17n,W.Small{ca},ls})

def found(+i:Nat,+xs:List<&2,Nat>,ls:W.Locals) -> K.Letters:
  +j = first(i)
  +k = second(i)
  +x = W.byte(xs,j)
  +y = W.byte(xs,k)
  +ca = L.value(x)
  +ready = tagged(ca,prefix(x,j,ls))
  K.pair(ca,L.value(y),ready,P.received(y,k,ready),Nat.is_lt(j,S.count(xs)),P.without_prior(i),Nat.is_lt(k,S.count(xs)))

def block() -> W.Code:
  W.Block{P.branch(),W.End{}}

def tail() -> W.Code:
  Q.select(Q.outer(),31n,9n)

def body() -> W.Code:
  Q.select(Q.outer(),13n,27n)

def run(c:W.Code,f:W.Flow,m:Nat) -> W.Flow:
  F.path(W.looped_within(c,f,m,3120n))

def leave(+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+next:W.Flow,
          ok:{P.call(P.branch(),ls,rows,m) == next : W.Flow}) ->
  {run(block(),P.active(ls,rows),m) == F.path(W.leave(next)) : W.Flow}:
  +f = W.looped_within(P.branch(),P.active(ls,rows),m,3120n)
  %Equal.sym(W.Flow,W.looped_within(W.End{},W.leave(f),m,3120n),W.leave(f),
             H.ended(~W.round_start,10n,3120n,W.leave(f),m)) :
    {F.path(_) == F.path(W.leave(next)) : W.Flow}
  F.leave(f,next,ok)

def after(+i:Nat,+p:Nat,+xs:List<&2,Nat>,+ca:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
          pos:{W.get(ls,9n) == W.Long{i} : W.Slot},
          len:{W.get(ls,7n) == W.Long{S.count(xs)} : W.Slot},
          ptr:{W.get(ls,26n) == W.Pointer{p,xs} : W.Slot}) ->
  {run(tail(),L.finish(R.CurrentA{},ca,0n,ls,rows),m) == F.path(W.leave(P.passed(i,xs,tagged(ca,ls),rows))) : W.Flow}:
  +f = L.finish(R.CurrentA{},ca,0n,ls,rows)
  +g = P.active(tagged(ca,ls),rows)
  Equal.trans(W.Flow,run(tail(),f,m),run(block(),g,m),F.path(W.leave(P.passed(i,xs,tagged(ca,ls),rows))),
    J.step(Q.select(Q.outer(),31n,8n),block(),f,m,g,P.capture(ca,ls,rows,m)),
    leave(tagged(ca,ls),rows,m,P.passed(i,xs,tagged(ca,ls),rows),
      P.complete(i,p,xs,tagged(ca,ls),rows,m,pos,len,ptr)))

def branch(+ca:Nat,+prior:Nat,+ls:W.Locals,+next:W.Locals,+rows:W.WordSpans,+skip:Bool,+valid:Bool) ->
  {F.path(W.leave(Bool.pick(W.Flow,skip,W.Jump{0n,ls,R.state(rows)},
                  Bool.pick(W.Flow,valid,P.active(next,rows),W.Trap{})))) ==
   flow(K.pair(ca,prior,ls,next,True{},skip,valid),rows) : W.Flow}:
  match skip valid:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def follow(+i:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+j:Nat,+k:Nat,+ok:Bool,
           bound:{k == second(i) : Nat},
           pos:{W.get(ls,9n) == W.Long{i} : W.Slot},
           len:{W.get(ls,7n) == W.Long{S.count(xs)} : W.Slot},
           ptr:{W.get(ls,26n) == W.Pointer{p,xs} : W.Slot}) ->
  {run(tail(),Bool.pick(W.Flow,ok,T.low(R.CurrentA{},j,xs,0n,ls,rows),W.Trap{}),m) ==
   flow(K.pair(L.value(W.byte(xs,j)),L.value(W.byte(xs,k)),tagged(L.value(W.byte(xs,j)),prefix(W.byte(xs,j),j,ls)),
      P.received(W.byte(xs,k),k,tagged(L.value(W.byte(xs,j)),prefix(W.byte(xs,j),j,ls))),
      ok,P.without_prior(i),Nat.is_lt(k,S.count(xs))),rows) : W.Flow}:
  match ok:
    case False{}: {==}
    case True{}:
      +x = W.byte(xs,j)
      +ca = L.value(x)
      +start = prefix(x,j,ls)
      +ready = tagged(ca,start)
      +q = second(i)
      +y = W.byte(xs,q)
      +f = L.finish(R.CurrentA{},ca,0n,start,rows)
      %Equal.sym(Nat,k,q,bound) :
        {run(tail(),f,m) == flow(K.pair(ca,L.value(W.byte(xs,_)),ready,P.received(W.byte(xs,_),_,ready),
          True{},P.without_prior(i),Nat.is_lt(_,S.count(xs))),rows) : W.Flow}
      Equal.trans(W.Flow,run(tail(),f,m),F.path(W.leave(P.passed(i,xs,ready,rows))),
        flow(K.pair(ca,L.value(y),ready,P.received(y,q,ready),True{},P.without_prior(i),Nat.is_lt(q,S.count(xs))),rows),
        after(i,p,xs,ca,start,rows,m,pos,len,ptr),
        branch(ca,L.value(y),ready,P.received(y,q,ready),rows,P.without_prior(i),Nat.is_lt(q,S.count(xs))))

def complete(+i:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
             +pos:{W.get(ls,9n) == W.Long{i} : W.Slot},
             +len:{W.get(ls,7n) == W.Long{S.count(xs)} : W.Slot},
             +ptr:{W.get(ls,26n) == W.Pointer{p,xs} : W.Slot}) ->
  {run(body(),P.active(ls,rows),m) == flow(found(i,xs,ls),rows) : W.Flow}:
  +j = first(i)
  +next = T.outcome(R.CurrentA{},j,xs,0n,ls,rows)
  Equal.trans(W.Flow,run(body(),P.active(ls,rows),m),run(tail(),next,m),flow(found(i,xs,ls),rows),
    J.step(D.code(R.CurrentA{}),tail(),P.active(ls,rows),m,next,T.completed(R.CurrentA{},i,p,xs,0n,ls,rows,m,pos,len,ptr)),
    follow(i,p,xs,ls,rows,m,j,second(i),Nat.is_lt(j,S.count(xs)),{==},pos,len,ptr))
