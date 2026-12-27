import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticWord.bend as U
import ./DiagnosticByte.bend as R
import ./DiagnosticFold.bend as D
import ./TripLoad.bend as L
import ./TripCross.bend as X
import ./TripGate.bend as G
import ./TripLower.bend as H
import ./TripRead.bend as T
import ./TripJoin.bend as J
import ./TripInnerModel.bend as I

# The first comparison operand stays on the stack throughout
# lower(b[j-2]). The block checks both byte pairs before the load
# from prev2, preserving the already computed minimum.
def body() -> W.Code:
  Q.select(Q.transpose(),8n,26n)

def checked() -> W.Code:
  Q.select(Q.transpose(),9n,25n)

def started(ls:W.Locals,rows:W.WordSpans,ca:Nat) -> W.Flow:
  W.Run{ls,H.stack(R.PriorB{},ca),R.state(rows)}

def read(+ca:Nat,+q:Nat,+ys:List<&2,Nat>,+k:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
         pos:{W.get(ls,13n) == W.Long{2n+k} : W.Slot},
         len:{W.get(ls,8n) == W.Long{S.count(ys)} : W.Slot},
         ptr:{W.get(ls,27n) == W.Pointer{q,ys} : W.Slot},
         fit:{Nat.is_lt(k,S.count(ys)) == True{} : Bool}) ->
  {L.run(D.code(R.PriorB{}),started(ls,rows,ca),m) == T.low(R.PriorB{},k,ys,ca,ls,rows) : W.Flow}:
  +site : R.Site = R.PriorB{}
  +raw = L.run(D.code(site),started(ls,rows,ca),m)
  +end = T.low(site,k,ys,ca,ls,rows)
  %Equal.sym(W.Flow,raw,T.outcome(site,T.sub(site,2n+k),ys,ca,ls,rows),
             T.completed(site,2n+k,q,ys,ca,ls,rows,m,pos,len,ptr)) :
    {_ == end : W.Flow}
  %Equal.sym(Nat,Cells.slot(Rows.Prev2{},k),k,Cells.predecessor(Rows.Prev2{},k)) :
    {T.outcome(site,_,ys,ca,ls,rows) == end : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(k,S.count(ys)),True{},fit) :
    {Bool.pick(W.Flow,_,end,W.Trap{}) == end : W.Flow}
  {==}

def history(+ys:List<&2,Nat>,+k:Nat,ls:W.Locals) -> W.Locals:
  H.locals(R.PriorB{},W.byte(ys,k),T.saved(R.PriorB{},k,ls))

def saved(+ys:List<&2,Nat>,+k:Nat,ls:W.Locals) -> W.Locals:
  G.tagged(I.byte(ys,k),history(ys,k,ls))

def matches(+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,+k:Nat) -> Bool:
  X.matches(ca,prior,cb,I.byte(ys,k))

def complete(+ca:Nat,+prior:Nat,+cb:Nat,+q:Nat,+ys:List<&2,Nat>,+k:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
             a:{W.get(ls,28n) == W.Small{ca} : W.Slot},
             b:{W.get(ls,29n) == W.Small{prior} : W.Slot},
             c:{W.get(ls,30n) == W.Small{cb} : W.Slot},
             pos:{W.get(ls,13n) == W.Long{2n+k} : W.Slot},
             len:{W.get(ls,8n) == W.Long{S.count(ys)} : W.Slot},
             ptr:{W.get(ls,27n) == W.Pointer{q,ys} : W.Slot},
             fit:{Nat.is_lt(k,S.count(ys)) == True{} : Bool}) ->
  {L.run(body(),U.stored(ls,rows),m) == G.gate(matches(ca,prior,cb,ys,k),saved(ys,k,ls),rows) : W.Flow}:
  +f = started(ls,rows,ca)
  +g = T.low(R.PriorB{},k,ys,ca,ls,rows)
  +goal = G.gate(matches(ca,prior,cb,ys,k),saved(ys,k,ls),rows)
  %Equal.sym(W.Slot,W.get(ls,28n),W.Small{ca},a) :
    {L.run(checked(),W.push(_,ls,W.EmptyStack{},U.live(rows)),m) == goal : W.Flow}
  Equal.trans(W.Flow,L.run(checked(),f,m),L.run(G.check(),g,m),goal,
    J.step(D.code(R.PriorB{}),G.check(),f,m,g,read(ca,q,ys,k,ls,rows,m,pos,len,ptr,fit)),
    G.matches(ca,prior,cb,I.byte(ys,k),history(ys,k,ls),rows,m,b,c))
