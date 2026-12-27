import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticByte.bend as R
import ./DiagnosticFold.bend as D
import ./TripBank.bend as B
import ./TripRead.bend as T
import ./TripLower.bend as L
import ./TripJoin.bend as J

# The default substitution price is one. Equality reaches a second
# assignment. Retain the actual register history in both cases.
def original(cb:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{30n,W.Small{cb},ls}

def full(ls:W.Locals) -> W.Locals:
  W.SetAt{14n,W.Long{1n},ls}

def free(ls:W.Locals) -> W.Locals:
  W.SetAt{14n,W.Long{0n},full(ls)}

def applied(flag:Bool,+ls:W.Locals) -> W.Locals:
  Bool.pick(W.Locals,flag,full(ls),free(ls))

def price(flag:Bool) -> Nat:
  Bool.pick(Nat,flag,1n,0n)

def active(ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  W.Run{ls,W.EmptyStack{},R.state(rows)}

def cost(ls:W.Locals,rows:W.WordSpans,m:Nat) -> W.Flow:
  F.path(W.looped_within(Q.cost(),active(ls,rows),m,3120n))

def after(v:W.Slot,ls:W.Locals,rows:W.WordSpans,+m:Nat) -> W.Flow:
  +tail = Q.select(Q.block(Q.cost(),2n),1n,5n)
  +start = W.push(v,full(ls),W.EmptyStack{},R.state(rows))
  +f = W.looped_within(tail,start,m,3120n)
  F.path(W.looped_within(W.End{},W.leave(f),m,3120n))

def selected(+ls:W.Locals,+rows:W.WordSpans,flag:Bool) ->
  {Bool.pick(W.Flow,flag,active(full(ls),rows),active(free(ls),rows)) ==
   active(applied(flag,ls),rows) : W.Flow}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def compared(+ca:Nat,+cb:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
             current:{W.get(ls,28n) == W.Small{ca} : W.Slot}) ->
  {cost(original(cb,ls),rows,m) == active(applied(Nat.is_ne(ca,cb),original(cb,ls)),rows) : W.Flow}:
  +ready = original(cb,ls)
  %Equal.sym(W.Slot,W.get(ls,28n),W.Small{ca},current) :
    {after(_,ready,rows,m) == active(applied(Nat.is_ne(ca,cb),ready),rows) : W.Flow}
  selected(ready,rows,Nat.is_ne(ca,cb))

def tail() -> W.Code:
  Q.select(Q.inner(),18n,7n)

def body() -> W.Code:
  Q.select(Q.inner(),0n,25n)

def stored(+cb:Nat,ls:W.Locals) -> W.Locals:
  original(cb,W.SetAt{19n,W.Small{cb},ls})

def copied(+ca:Nat,+cb:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
           current:{W.get(ls,28n) == W.Small{ca} : W.Slot}) ->
  {F.path(W.looped_within(tail(),L.finish(R.CurrentB{},cb,0n,ls,rows),m,3120n)) ==
   active(applied(Nat.is_ne(ca,cb),stored(cb,ls)),rows) : W.Flow}:
  compared(ca,cb,W.SetAt{19n,W.Small{cb},ls},rows,m,current)

def history(x:Nat,j:Nat,ls:W.Locals) -> W.Locals:
  L.locals(R.CurrentB{},x,T.saved(R.CurrentB{},j,ls))

def charged(+ca:Nat,+cb:Nat,x:Nat,j:Nat,ls:W.Locals) -> W.Locals:
  applied(Nat.is_ne(ca,cb),stored(cb,history(x,j,ls)))

def follow(+ca:Nat,+ys:List<&2,Nat>,+j:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+fit:Bool,
           current:{W.get(ls,28n) == W.Small{ca} : W.Slot}) ->
  {F.path(W.looped_within(tail(),Bool.pick(W.Flow,fit,T.low(R.CurrentB{},j,ys,0n,ls,rows),W.Trap{}),m,3120n)) ==
   Bool.pick(W.Flow,fit,active(charged(ca,L.value(W.byte(ys,j)),W.byte(ys,j),j,ls),rows),W.Trap{}) : W.Flow}:
  match fit:
    case False{}: {==}
    case True{}:
      +x = W.byte(ys,j)
      copied(ca,L.value(x),history(x,j,ls),rows,m,current)

def same(+ca:Nat,+ys:List<&2,Nat>,+j:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  +x = W.byte(ys,j)
  Bool.pick(W.Flow,Nat.is_lt(j,S.count(ys)),active(charged(ca,L.value(x),x,j,ls),rows),W.Trap{})

def complete(+ca:Nat,+q:Nat,+ys:List<&2,Nat>,+j:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
             current:{W.get(ls,28n) == W.Small{ca} : W.Slot},
             key:{W.get(ls,13n) == W.Long{j} : W.Slot},
             len:{W.get(ls,8n) == W.Long{S.count(ys)} : W.Slot},
             ptr:{W.get(ls,27n) == W.Pointer{q,ys} : W.Slot}) ->
  {F.path(W.looped_within(body(),active(ls,rows),m,3120n)) ==
   same(ca,ys,T.sub(R.CurrentB{},j),ls,rows) : W.Flow}:
  +n = T.sub(R.CurrentB{},j)
  +f = active(ls,rows)
  +g = T.outcome(R.CurrentB{},n,ys,0n,ls,rows)
  Equal.trans(W.Flow,F.path(W.looped_within(body(),f,m,3120n)),F.path(W.looped_within(tail(),g,m,3120n)),
    same(ca,ys,n,ls,rows),
    J.step(D.code(R.CurrentB{}),tail(),f,m,g,T.completed(R.CurrentB{},j,q,ys,0n,ls,rows,m,key,len,ptr)),
    follow(ca,ys,n,ls,rows,m,Nat.is_lt(n,S.count(ys)),current))

def preserved(+ls:W.Locals,flag:Bool) ->
  {B.live(applied(flag,ls)) == B.live(ls) : W.Locals}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def retained(+j:Nat,+cb:Nat,+ls:W.Locals,flag:Bool) ->
  {W.get(applied(flag,stored(cb,W.SetAt{13n,W.Long{j},ls})),14n) == W.Long{price(flag)} : W.Slot}:
  match flag:
    case True{}: {==}
    case False{}: {==}
