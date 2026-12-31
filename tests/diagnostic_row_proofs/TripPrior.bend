import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticFold.bend as D
import ./DiagnosticByte.bend as R
import ./TripLower.bend as L
import ./TripRead.bend as T
import ./TripJoin.bend as J

# The actual first-row fallback is an i32 flag. No older character is
# examined until the inner loop reaches its transposition guard.
def without_prior(i:Nat) -> Bool:
  Cmp.is_le(Z.compare(i,1n))

def saved(i:Nat,prev:Nat) -> W.Slot:
  Bool.pick(W.Slot,without_prior(i),W.Flag{False{}},W.Small{prev})

def tagged(ca:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{29n,W.Flag{False{}},W.SetAt{28n,W.Small{ca},ls}}

def active(ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  W.Run{ls,W.EmptyStack{},R.state(rows)}

def capture(+ca:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {F.path(W.looped_within(Q.select(Q.outer(),31n,8n),L.finish(R.CurrentA{},ca,0n,ls,rows),m,3120n)) ==
   active(tagged(ca,W.SetAt{17n,W.Small{ca},ls}),rows) : W.Flow}:
  {==}

def branch() -> W.Code:
  Q.block(Q.outer(),39n)

def body() -> W.Code:
  Q.select(branch(),4n,22n)

def tail() -> W.Code:
  Q.select(branch(),22n,4n)

def call(+code:W.Code,ls:W.Locals,rows:W.WordSpans,m:Nat) -> W.Flow:
  F.path(W.looped_within(code,active(ls,rows),m,3120n))

def gate(+i:Nat,+ls:W.Locals,+rows:W.WordSpans,next:W.Flow) -> W.Flow:
  Bool.pick(W.Flow,without_prior(i),W.Jump{0n,ls,R.state(rows)},next)

def header(+i:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
           eq:{W.get(ls,9n) == W.Long{i} : W.Slot}) ->
  {call(branch(),ls,rows,m) == gate(i,ls,rows,call(body(),ls,rows,m)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,9n),W.Long{i},eq) :
    {F.path(W.looped_within(Q.select(branch(),1n,25n),W.push(_,ls,W.EmptyStack{},R.state(rows)),m,3120n)) ==
     gate(i,ls,rows,call(body(),ls,rows,m)) : W.Flow}
  {==}

def received(+x:Nat,+j:Nat,ls:W.Locals) -> W.Locals:
  +prior = L.value(x)
  +started = L.locals(R.PriorA{},x,T.saved(R.PriorA{},j,ls))
  W.SetAt{29n,W.Small{prior},W.SetAt{18n,W.Small{prior},started}}

def finish(+j:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+fit:Bool) ->
  {F.path(W.looped_within(tail(),Bool.pick(W.Flow,fit,T.low(R.PriorA{},j,xs,0n,ls,rows),W.Trap{}),m,3120n)) ==
   Bool.pick(W.Flow,fit,active(received(W.byte(xs,j),j,ls),rows),W.Trap{}) : W.Flow}:
  match fit:
    case False{}: {==}
    case True{}: {==}

def checked(+j:Nat,+xs:List<&2,Nat>,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_lt(j,S.count(xs)),active(received(W.byte(xs,j),j,ls),rows),W.Trap{})

def execute(+i:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
            pos:{W.get(ls,9n) == W.Long{i} : W.Slot},
            len:{W.get(ls,7n) == W.Long{S.count(xs)} : W.Slot},
            ptr:{W.get(ls,26n) == W.Pointer{p,xs} : W.Slot}) ->
  {call(body(),ls,rows,m) == checked(T.sub(R.PriorA{},i),xs,ls,rows) : W.Flow}:
  +j = T.sub(R.PriorA{},i)
  +found = T.outcome(R.PriorA{},j,xs,0n,ls,rows)
  Equal.trans(W.Flow,call(body(),ls,rows,m),F.path(W.looped_within(tail(),found,m,3120n)),checked(j,xs,ls,rows),
    J.step(D.code(R.PriorA{}),tail(),active(ls,rows),m,found,T.completed(R.PriorA{},i,p,xs,0n,ls,rows,m,pos,len,ptr)),
    finish(j,xs,ls,rows,m,Nat.is_lt(j,S.count(xs))))

def passed(+i:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+rows:W.WordSpans) -> W.Flow:
  gate(i,ls,rows,checked(T.sub(R.PriorA{},i),xs,ls,rows))

def complete(+i:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
             +pos:{W.get(ls,9n) == W.Long{i} : W.Slot},
             len:{W.get(ls,7n) == W.Long{S.count(xs)} : W.Slot},
             ptr:{W.get(ls,26n) == W.Pointer{p,xs} : W.Slot}) ->
  {call(branch(),ls,rows,m) == passed(i,xs,ls,rows) : W.Flow}:
  %Equal.sym(W.Flow,call(branch(),ls,rows,m),gate(i,ls,rows,call(body(),ls,rows,m)),header(i,ls,rows,m,pos)) :
    {_ == passed(i,xs,ls,rows) : W.Flow}
  %Equal.sym(W.Flow,call(body(),ls,rows,m),checked(T.sub(R.PriorA{},i),xs,ls,rows),execute(i,p,xs,ls,rows,m,pos,len,ptr)) :
    {gate(i,ls,rows,_) == passed(i,xs,ls,rows) : W.Flow}
  {==}
