import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripCopy.bend as C
import ./TripFlow.bend as H
import ./TripLoad.bend as L
import ./TripCandidate.bend as P
import ./TripPrice.bend as A

# Each of the last three candidates has a conditional second load.
# Its first resolver writes a temporary address and the underlying
# predecessor index. Neither the price nor the input row changes.
def input(+r:Rows.Row,+j:Nat,+ls:W.Locals) ->
  {W.get(Cells.pins(r,j,ls),0n) == W.get(ls,0n) : W.Slot}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def base(+r:Rows.Row,+j:Nat,+ls:W.Locals) ->
  {W.get(Cells.pins(r,j,ls),P.reg(r)) == W.get(ls,P.reg(r)) : W.Slot}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def column(+r:Rows.Row,+j:Nat,+ls:W.Locals) ->
  {W.get(Cells.pins(r,j,ls),13n) == W.get(ls,13n) : W.Slot}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def fee(+r:Rows.Row,+j:Nat,+ls:W.Locals) ->
  {A.fee(r,Cells.pins(r,j,ls)) == A.fee(r,ls) : W.Slot}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def current(+r:Rows.Row,+j:Nat,+ls:W.Locals) ->
  {W.get(Cells.pins(r,j,ls),15n) == W.get(ls,15n) : W.Slot}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def done(last:Bool,+r:Rows.Row,+v:Nat,best:Nat,+ls:W.Locals,+rows:W.WordSpans,m:Nat) -> W.Flow:
  match last:
    case False{}: A.branch(r,v,best,ls,rows,m)
    case True{}: U.stored(A.saved(v,ls),rows)

def finish(+last:Bool,+r:Rows.Row,+v:Nat,+best:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
           best_at:{W.get(ls,15n) == W.Long{best} : W.Slot}) ->
  {A.run(r,last,2n,U.loaded(v,ls,rows),m) == done(last,r,v,best,ls,rows,m) : W.Flow}:
  match last:
    case False{}: A.compared(r,v,best,ls,rows,m,best_at)
    case True{}: A.stored(r,v,ls,rows,m)

def access(+last:Bool,+r:Rows.Row,+j:Nat,+g:D.Grid,+best:Nat,+cost:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+m:Nat,
           source:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot},
           ptr:{W.get(ls,P.reg(r)) == P.base(r) : W.Slot},
           pos:{W.get(ls,13n) == W.Long{Cells.column(r,j)} : W.Slot},
           price:{A.fee(r,ls) == W.Long{Cells.price(r,cost)} : W.Slot},
           best_at:{W.get(ls,15n) == W.Long{best} : W.Slot},
           fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {P.from(r,A.rest(r,last),ls,g,m) ==
   done(last,r,Cells.candidate(r,j,g,cost),best,Cells.pins(r,j,ls),C.rows(g),m) : W.Flow}:
  +v = Cells.candidate(r,j,g,cost)
  +rows = C.rows(g)
  +rest = A.rest(r,last)
  +next = Cells.pins(r,j,ls)
  +a = P.found(r,j,g,ls,m,rest)
  +b = A.run(r,last,2n,U.loaded(v,next,rows),m)
  +goal = done(last,r,v,best,next,rows,m)
  +same : W.Slot = W.DirectSlice{p,S.count(xs),xs}
  +due : W.Slot = W.Long{Cells.price(r,cost)}
  %Equal.sym(W.Flow,P.from(r,rest,ls,g,m),a,P.fetched(r,rest,ls,g,m,j,ptr,pos,fit)) :
    {_ == goal : W.Flow}
  Equal.trans(W.Flow,a,b,goal,
    A.charged(r,last,Rows.value(r,j,g),Cells.price(r,cost),next,rows,m,p,xs,
      Equal.trans(W.Slot,A.fee(r,next),A.fee(r,ls),due,fee(r,j,ls),price),
      Equal.trans(W.Slot,W.get(next,0n),W.get(ls,0n),same,input(r,j,ls),source)),
    finish(last,r,v,best,next,rows,m,
      Equal.trans(W.Slot,W.get(next,15n),W.get(ls,15n),W.Long{best},current(r,j,ls),best_at)))

def memory(+g:D.Grid) -> {U.live(C.rows(g)) == D.state(g) : W.State}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def again(+r:Rows.Row,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {A.run(r,False{},5n,U.stored(ls,C.rows(g)),m) == P.from(r,Cells.final(r),ls,g,m) : W.Flow}:
  %Equal.sym(W.State,U.live(C.rows(g)),D.state(g),memory(g)) :
    {A.run(r,False{},5n,W.Run{ls,W.EmptyStack{},_},m) == P.from(r,Cells.final(r),ls,g,m) : W.Flow}
  %Equal.sym(W.Code,Q.select(Cells.tail(r),5n,28n),P.chunk(r,0n,20n,Cells.final(r)),P.again(r)) :
    {L.run(_,W.Run{ls,W.EmptyStack{},D.state(g)},m) == P.from(r,Cells.final(r),ls,g,m) : W.Flow}
  {==}

def outcome(+r:Rows.Row,+j:Nat,+v:Nat,+best:Nat,ls:W.Locals,+rows:W.WordSpans) -> W.Flow:
  +once = Cells.pins(r,j,ls)
  +twice = Cells.pins(r,j,once)
  Bool.pick(W.Flow,A.keep(v,best),W.Jump{0n,once,U.live(rows)},U.stored(A.saved(v,twice),rows))

def tested(+r:Rows.Row,+j:Nat,+g:D.Grid,+best:Nat,+cost:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+m:Nat,
           +source:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot},
           +ptr:{W.get(ls,P.reg(r)) == P.base(r) : W.Slot},
           +pos:{W.get(ls,13n) == W.Long{Cells.column(r,j)} : W.Slot},
           +price:{A.fee(r,ls) == W.Long{Cells.price(r,cost)} : W.Slot},
           +best_at:{W.get(ls,15n) == W.Long{best} : W.Slot},
           +fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(Cells.body(r),W.Run{ls,W.EmptyStack{},D.state(g)},m) ==
   outcome(r,j,Cells.candidate(r,j,g,cost),best,ls,C.rows(g)) : W.Flow}:
  +v = Cells.candidate(r,j,g,cost)
  +once = Cells.pins(r,j,ls)
  +twice = Cells.pins(r,j,once)
  +f : W.Flow = W.Run{ls,W.EmptyStack{},D.state(g)}
  +rows = C.rows(g)
  +a = P.from(r,Cells.tail(r),ls,g,m)
  +b = A.branch(r,v,best,once,rows,m)
  +c = A.run(r,False{},5n,U.stored(once,rows),m)
  +d = P.from(r,Cells.final(r),once,g,m)
  +e = U.stored(A.saved(v,twice),rows)
  +goal = outcome(r,j,v,best,ls,rows)
  +stop : W.Flow = W.Jump{0n,once,U.live(rows)}
  %Equal.sym(W.Code,Cells.body(r),P.chunk(r,0n,20n,Cells.tail(r)),P.split(r)) :
    {L.run(_,f,m) == goal : W.Flow}
  %Equal.sym(W.Flow,a,b,access(False{},r,j,g,best,cost,p,xs,ls,m,source,ptr,pos,price,best_at,fit)) :
    {_ == goal : W.Flow}
  %Equal.sym(W.Flow,c,d,again(r,once,g,m)) :
    {Bool.pick(W.Flow,A.keep(v,best),stop,_) == goal : W.Flow}
  %Equal.sym(W.Flow,d,e,
    access(True{},r,j,g,best,cost,p,xs,once,m,
      Equal.trans(W.Slot,W.get(once,0n),W.get(ls,0n),W.DirectSlice{p,S.count(xs),xs},input(r,j,ls),source),
      Equal.trans(W.Slot,W.get(once,P.reg(r)),W.get(ls,P.reg(r)),P.base(r),base(r,j,ls),ptr),
      Equal.trans(W.Slot,W.get(once,13n),W.get(ls,13n),W.Long{Cells.column(r,j)},column(r,j,ls),pos),
      Equal.trans(W.Slot,A.fee(r,once),A.fee(r,ls),W.Long{Cells.price(r,cost)},fee(r,j,ls),price),
      Equal.trans(W.Slot,W.get(once,15n),W.get(ls,15n),W.Long{best},current(r,j,ls),best_at),fit)) :
    {Bool.pick(W.Flow,A.keep(v,best),stop,_) == goal : W.Flow}
  {==}

def chosen(+once:W.Locals,twice:W.Locals,v:Nat,keep:Bool) -> W.Locals:
  Bool.pick(W.Locals,keep,once,A.saved(v,twice))

def updated(+r:Rows.Row,+j:Nat,+v:Nat,best:Nat,ls:W.Locals) -> W.Locals:
  +once = Cells.pins(r,j,ls)
  chosen(once,Cells.pins(r,j,once),v,A.keep(v,best))

def picked(+once:W.Locals,+twice:W.Locals,+v:Nat,+rows:W.WordSpans,+keep:Bool) ->
  {F.path(W.leave(Bool.pick(W.Flow,keep,W.Jump{0n,once,U.live(rows)},U.stored(A.saved(v,twice),rows)))) ==
   U.stored(chosen(once,twice,v,keep),rows) : W.Flow}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def leave(+f:W.Flow,+g:W.Flow,+m:Nat,ok:{F.path(f) == g : W.Flow}) ->
  {L.run(W.End{},W.leave(f),m) == F.path(W.leave(g)) : W.Flow}:
  %Equal.sym(W.Flow,W.looped_within(W.End{},W.leave(f),m,3120n),W.leave(f),
             H.ended(~W.round_start,10n,3120n,W.leave(f),m)) : {F.path(_) == F.path(W.leave(g)) : W.Flow}
  F.leave(f,g,ok)

def block(+r:Rows.Row) ->
  {Cells.code(r) == W.Block{Cells.body(r),W.End{}} : W.Code}:
  match r:
    case Rows.Prev2{}: {==}
    case Rows.Prev{}: {==}
    case Rows.Curr{}: {==}

def complete(+r:Rows.Row,+j:Nat,+g:D.Grid,+best:Nat,+cost:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+m:Nat,
             source:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot},
             ptr:{W.get(ls,P.reg(r)) == P.base(r) : W.Slot},
             pos:{W.get(ls,13n) == W.Long{Cells.column(r,j)} : W.Slot},
             price:{A.fee(r,ls) == W.Long{Cells.price(r,cost)} : W.Slot},
             best_at:{W.get(ls,15n) == W.Long{best} : W.Slot},
             fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(Cells.code(r),U.stored(ls,C.rows(g)),m) ==
   U.stored(updated(r,j,Cells.candidate(r,j,g,cost),best,ls),C.rows(g)) : W.Flow}:
  +v = Cells.candidate(r,j,g,cost)
  +rows = C.rows(g)
  +once = Cells.pins(r,j,ls)
  +start : W.Flow = W.Run{ls,W.EmptyStack{},D.state(g)}
  +f = W.looped_within(Cells.body(r),start,m,3120n)
  +g1 = outcome(r,j,v,best,ls,rows)
  +goal = U.stored(updated(r,j,v,best,ls),rows)
  %Equal.sym(W.State,U.live(rows),D.state(g),memory(g)) :
    {L.run(Cells.code(r),W.Run{ls,W.EmptyStack{},_},m) == goal : W.Flow}
  %Equal.sym(W.Code,Cells.code(r),W.Block{Cells.body(r),W.End{}},block(r)) :
    {L.run(_,start,m) == goal : W.Flow}
  Equal.trans(W.Flow,L.run(W.End{},W.leave(f),m),F.path(W.leave(g1)),goal,
    leave(f,g1,m,tested(r,j,g,best,cost,p,xs,ls,m,source,ptr,pos,price,best_at,fit)),
    picked(once,Cells.pins(r,j,once),v,rows,A.keep(v,best)))
