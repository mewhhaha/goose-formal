import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripMinimum.bend as M
import ./TripPrice.bend as A
import ./TripBank.bend as B

# On a tie the block exits before the assignment. Keep the two
# histories distinct and expose just the registers of the next round.
def body() -> W.Code:
  Q.block(Q.minimum(),0n)

def at(n:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(Q.select(body(),n,6n),f,m)

def saved(v:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{v},ls}

def chosen(+ls:W.Locals,v:Nat,keep:Bool) -> W.Locals:
  Bool.pick(W.Locals,keep,ls,saved(v,ls))

def updated(+v:Nat,low:Nat,ls:W.Locals) -> W.Locals:
  chosen(ls,v,A.keep(v,low))

def outcome(+ls:W.Locals,+rows:W.WordSpans,v:Nat,keep:Bool) -> W.Flow:
  Bool.pick(W.Flow,keep,W.Jump{0n,ls,U.live(rows)},U.stored(saved(v,ls),rows))

def selected(+ls:W.Locals,+rows:W.WordSpans,+v:Nat,+keep:Bool) ->
  {F.path(W.leave(outcome(ls,rows,v,keep))) == U.stored(chosen(ls,v,keep),rows) : W.Flow}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def pushed(n:Nat,x:W.Slot,stack:W.Stack,ls:W.Locals,rows:W.WordSpans,m:Nat) -> W.Flow:
  at(n,W.push(x,ls,stack,U.live(rows)),m)

def run(+v:Nat,+low:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
        +value:{W.get(ls,15n) == W.Long{v} : W.Slot},prior:{W.get(ls,10n) == W.Long{low} : W.Slot}) ->
  {L.run(body(),U.stored(ls,rows),m) == outcome(ls,rows,v,A.keep(v,low)) : W.Flow}:
  +goal = outcome(ls,rows,v,A.keep(v,low))
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{v},value) :
    {pushed(1n,_,W.EmptyStack{},ls,rows,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,10n),W.Long{low},prior) :
    {pushed(2n,_,W.Push{W.Long{v},W.EmptyStack{}},ls,rows,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,15n),W.Long{v},value) :
    {Bool.pick(W.Flow,A.keep(v,low),W.Jump{0n,ls,U.live(rows)},pushed(5n,_,W.EmptyStack{},ls,rows,m)) ==
     goal : W.Flow}
  {==}

def complete(+v:Nat,+low:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
             value:{W.get(ls,15n) == W.Long{v} : W.Slot},prior:{W.get(ls,10n) == W.Long{low} : W.Slot}) ->
  {L.run(Q.minimum(),U.stored(ls,rows),m) == U.stored(updated(v,low,ls),rows) : W.Flow}:
  +f = W.looped_within(body(),U.stored(ls,rows),m,3120n)
  +end = outcome(ls,rows,v,A.keep(v,low))
  Equal.trans(W.Flow,L.run(Q.minimum(),U.stored(ls,rows),m),F.path(W.leave(end)),U.stored(updated(v,low,ls),rows),
    M.leave(f,end,m,run(v,low,ls,rows,m,value,prior)),selected(ls,rows,v,A.keep(v,low)))

def settled(+ls:W.Locals,+bank:W.Locals,+v:Nat,+low:Nat,+keep:Bool,
            eq:{B.live(ls) == B.live(bank) : W.Locals},get:{W.get(bank,10n) == W.Long{low} : W.Slot}) ->
  {B.live(chosen(ls,v,keep)) ==
   B.live(W.SetAt{10n,W.Long{Bool.pick(Nat,keep,low,v)},B.live(bank)}) : W.Locals}:
  match keep:
    case True{}:
      %get : {B.live(ls) == B.live(W.SetAt{10n,_,B.live(bank)}) : W.Locals}
      eq
    case False{}:
      %eq : {B.live(saved(v,ls)) == B.live(W.SetAt{10n,W.Long{v},_}) : W.Locals}
      {==}
