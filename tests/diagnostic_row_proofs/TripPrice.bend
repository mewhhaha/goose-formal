import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DiagnosticCode.bend as Q
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L

# A diagonal move adds the current substitution price in slot 14.
# Each other move adds the literal one. Both uses of the candidate
# (test and assignment) use the same price and i64 addition rule.
def fee(r:Rows.Row,ls:W.Locals) -> W.Slot:
  match r:
    case Rows.Prev2{}: W.Long{1n}
    case Rows.Prev{}: W.get(ls,14n)
    case Rows.Curr{}: W.Long{1n}

def rest(r:Rows.Row,last:Bool) -> W.Code:
  match last:
    case False{}: Cells.tail(r)
    case True{}: Cells.final(r)

def run(r:Rows.Row,last:Bool,i:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(Q.select(rest(r,last),i,28n),f,m)

def over(r:Rows.Row,last:Bool,v:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat,operand:W.Slot) -> W.Flow:
  run(r,last,1n,W.push(operand,ls,W.Push{W.Long{v},W.EmptyStack{}},U.live(rows)),m)

def add(r:Rows.Row,last:Bool,v:Nat,by:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat,buffer:W.Slot) -> W.Flow:
  run(r,last,2n,W.add64(v,by,buffer,ls,W.EmptyStack{},U.live(rows)),m)

def opened(+r:Rows.Row,+last:Bool,+v:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {L.run(rest(r,last),U.loaded(v,ls,rows),m) == over(r,last,v,ls,rows,m,fee(r,ls)) : W.Flow}:
  match r last:
    case Rows.Prev2{} False{}: {==}
    case Rows.Prev2{} True{}: {==}
    case Rows.Prev{} False{}: {==}
    case Rows.Prev{} True{}: {==}
    case Rows.Curr{} False{}: {==}
    case Rows.Curr{} True{}: {==}

def pushed(+r:Rows.Row,+last:Bool,+v:Nat,+by:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {over(r,last,v,ls,rows,m,W.Long{by}) == add(r,last,v,by,ls,rows,m,W.get(ls,0n)) : W.Flow}:
  match r last:
    case Rows.Prev2{} False{}: {==}
    case Rows.Prev2{} True{}: {==}
    case Rows.Prev{} False{}: {==}
    case Rows.Prev{} True{}: {==}
    case Rows.Curr{} False{}: {==}
    case Rows.Curr{} True{}: {==}

def charged(+r:Rows.Row,+last:Bool,+v:Nat,+by:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
            price:{fee(r,ls) == W.Long{by} : W.Slot},
            input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}) ->
  {L.run(rest(r,last),U.loaded(v,ls,rows),m) ==
   run(r,last,2n,U.loaded(S.sum(64n,v,by),ls,rows),m) : W.Flow}:
  +goal = run(r,last,2n,U.loaded(S.sum(64n,v,by),ls,rows),m)
  +a = over(r,last,v,ls,rows,m,fee(r,ls))
  +b = over(r,last,v,ls,rows,m,W.Long{by})
  +c = add(r,last,v,by,ls,rows,m,W.get(ls,0n))
  %Equal.sym(W.Flow,L.run(rest(r,last),U.loaded(v,ls,rows),m),a,opened(r,last,v,ls,rows,m)) :
    {_ == goal : W.Flow}
  %Equal.sym(W.Slot,fee(r,ls),W.Long{by},price) : {over(r,last,v,ls,rows,m,_) == goal : W.Flow}
  %Equal.sym(W.Flow,b,c,pushed(r,last,v,by,ls,rows,m)) : {_ == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),W.DirectSlice{p,S.count(xs),xs},input) :
    {add(r,last,v,by,ls,rows,m,_) == goal : W.Flow}
  {==}

def compare(r:Rows.Row,v:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat,current:W.Slot) -> W.Flow:
  run(r,False{},3n,W.push(current,ls,W.Push{W.Long{v},W.EmptyStack{}},U.live(rows)),m)

def keep(v:Nat,best:Nat) -> Bool:
  Cmp.is_ge(Z.compare(v,best))

def branch(+r:Rows.Row,v:Nat,best:Nat,+ls:W.Locals,+rows:W.WordSpans,m:Nat) -> W.Flow:
  Bool.pick(W.Flow,keep(v,best),W.Jump{0n,ls,U.live(rows)},run(r,False{},5n,U.stored(ls,rows),m))

def first(+r:Rows.Row,+v:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {run(r,False{},2n,U.loaded(v,ls,rows),m) == compare(r,v,ls,rows,m,W.get(ls,15n)) : W.Flow}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def second(+r:Rows.Row,+v:Nat,+best:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {compare(r,v,ls,rows,m,W.Long{best}) == branch(r,v,best,ls,rows,m) : W.Flow}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def compared(+r:Rows.Row,+v:Nat,+best:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
             current:{W.get(ls,15n) == W.Long{best} : W.Slot}) ->
  {run(r,False{},2n,U.loaded(v,ls,rows),m) == branch(r,v,best,ls,rows,m) : W.Flow}:
  +a = compare(r,v,ls,rows,m,W.get(ls,15n))
  %Equal.sym(W.Flow,run(r,False{},2n,U.loaded(v,ls,rows),m),a,first(r,v,ls,rows,m)) :
    {_ == branch(r,v,best,ls,rows,m) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{best},current) :
    {compare(r,v,ls,rows,m,_) == branch(r,v,best,ls,rows,m) : W.Flow}
  second(r,v,best,ls,rows,m)

def saved(v:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{15n,W.Long{v},ls}

def stored(+r:Rows.Row,+v:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {run(r,True{},2n,U.loaded(v,ls,rows),m) == U.stored(saved(v,ls),rows) : W.Flow}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}
