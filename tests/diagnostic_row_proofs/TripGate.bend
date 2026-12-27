import Base
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticWord.bend as U
import ./DiagnosticByte.bend as R
import ./TripLoad.bend as L
import ./TripCross.bend as X
import ./TripLower.bend as H
import ./TripBank.bend as B
import ./DistanceCells.bend as C

# Both pairs of short-circuit comparisons leave the locals and
# operand stack untouched. Branch 0 skips the candidate update.
def stop(ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  W.Jump{0n,ls,U.live(rows)}

def gate(proceed:Bool,+ls:W.Locals,+rows:W.WordSpans) -> W.Flow:
  Bool.pick(W.Flow,proceed,U.stored(ls,rows),stop(ls,rows))

def selected(+a:Bool,+b:Bool,+ls:W.Locals,+rows:W.WordSpans) ->
  {Bool.pick(W.Flow,a,stop(ls,rows),Bool.pick(W.Flow,b,stop(ls,rows),U.stored(ls,rows))) ==
   gate(X.passes(a,b),ls,rows) : W.Flow}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def bounds() -> W.Code:
  Q.select(Q.transpose(),0n,8n)

def row(ls:W.Locals,rows:W.WordSpans,m:Nat,i:W.Slot) -> W.Flow:
  L.run(Q.select(bounds(),1n,7n),W.push(i,ls,W.EmptyStack{},U.live(rows)),m)

def col(i:Nat,+ls:W.Locals,+rows:W.WordSpans,m:Nat,j:W.Slot) -> W.Flow:
  +tail = L.run(Q.select(bounds(),5n,3n),W.push(j,ls,W.EmptyStack{},U.live(rows)),m)
  Bool.pick(W.Flow,Cmp.is_le(Z.compare(i,1n)),stop(ls,rows),tail)

def dimensions(+i:Nat,+j:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
               first:{W.get(ls,9n) == W.Long{i} : W.Slot},
               second:{W.get(ls,13n) == W.Long{j} : W.Slot}) ->
  {L.run(bounds(),U.stored(ls,rows),m) == gate(X.dimensions(i,j),ls,rows) : W.Flow}:
  +goal = gate(X.dimensions(i,j),ls,rows)
  %Equal.sym(W.Slot,W.get(ls,9n),W.Long{i},first) : {row(ls,rows,m,_) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,13n),W.Long{j},second) : {col(i,ls,rows,m,_) == goal : W.Flow}
  selected(Cmp.is_le(Z.compare(i,1n)),Cmp.is_le(Z.compare(j,1n)),ls,rows)

def check() -> W.Code:
  Q.select(Q.transpose(),27n,7n)

def tagged(v:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{20n,W.Small{v},ls}

def left(ca:Nat,older:Nat,+ls:W.Locals,+rows:W.WordSpans,m:Nat,prior:W.Slot) -> W.Flow:
  +tail = L.run(Q.select(check(),4n,3n),W.push(prior,ls,W.EmptyStack{},U.live(rows)),m)
  Bool.pick(W.Flow,Nat.is_ne(ca,older),stop(ls,rows),tail)

def right(ca:Nat,prior:Nat,older:Nat,+ls:W.Locals,+rows:W.WordSpans,m:Nat,cb:W.Slot) -> W.Flow:
  +stack : W.Stack = W.Push{W.Small{prior},W.EmptyStack{}}
  +tail = L.run(Q.select(check(),5n,2n),W.push(cb,ls,stack,U.live(rows)),m)
  Bool.pick(W.Flow,Nat.is_ne(ca,older),stop(ls,rows),tail)

def matches(+ca:Nat,+prior:Nat,+cb:Nat,+older:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
            previous:{W.get(ls,29n) == W.Small{prior} : W.Slot},
            current:{W.get(ls,30n) == W.Small{cb} : W.Slot}) ->
  {L.run(check(),H.finish(R.PriorB{},older,ca,ls,rows),m) ==
   gate(X.matches(ca,prior,cb,older),tagged(older,ls),rows) : W.Flow}:
  +saved = tagged(older,ls)
  +goal = gate(X.matches(ca,prior,cb,older),saved,rows)
  %Equal.sym(W.Slot,W.get(ls,29n),W.Small{prior},previous) :
    {left(ca,older,saved,rows,m,_) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,30n),W.Small{cb},current) :
    {right(ca,prior,older,saved,rows,m,_) == goal : W.Flow}
  selected(Nat.is_ne(ca,older),Nat.is_ne(prior,cb),saved,rows)

def previous(+a:Bool,+b:Bool,+prior:Nat,ok:{X.passes(a,b) == True{} : Bool}) ->
  {Bool.pick(W.Slot,a,W.Flag{False{}},W.Small{prior}) == W.Small{prior} : W.Slot}:
  match a:
    case True{}:
      C.fail({W.Flag{False{}} == W.Small{prior} : W.Slot},ok)
    case False{}: {==}

def valid(+i:Nat,+j:Nat,+prior:Nat,ok:{X.dimensions(i,j) == True{} : Bool}) ->
  {B.prior(i,prior) == W.Small{prior} : W.Slot}:
  previous(Cmp.is_le(Z.compare(i,1n)),Cmp.is_le(Z.compare(j,1n)),prior,ok)

def short(a:Bool) -> {X.passes(a,True{}) == False{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}
