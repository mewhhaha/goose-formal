import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripMinimum.bend as M

# The signed comparison in the optimized caller branches around the
# return sequence on equality. The other branch sets the result and
# crosses the inner block, row body and enclosing scheduled blocks.
def body() -> W.Code:
  Q.block(Q.cutoff(),0n)

def at(n:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(Q.select(body(),n,9n),f,m)

def saved(limit:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{S.sum(64n,limit,1n)},ls}

def returned(limit:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  W.Jump{4n,saved(limit,ls),U.live(rows)}

def before(limit:Nat,+ls:W.Locals,+rows:W.WordSpans,keep:Bool) -> W.Flow:
  Bool.pick(W.Flow,keep,W.Jump{0n,ls,U.live(rows)},returned(limit,ls,rows))

def after(limit:Nat,+ls:W.Locals,+rows:W.WordSpans,keep:Bool) -> W.Flow:
  Bool.pick(W.Flow,keep,U.stored(ls,rows),W.Jump{3n,saved(limit,ls),U.live(rows)})

def resolved(+limit:Nat,+ls:W.Locals,+rows:W.WordSpans,+keep:Bool) ->
  {F.path(W.leave(before(limit,ls,rows,keep))) == after(limit,ls,rows,keep) : W.Flow}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def pushed(n:Nat,v:W.Slot,stack:W.Stack,ls:W.Locals,rows:W.WordSpans,m:Nat) -> W.Flow:
  at(n,W.push(v,ls,stack,U.live(rows)),m)

def finish(+limit:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
           bound:{W.get(ls,2n) == W.Long{limit} : W.Slot},
           input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}) ->
  {at(4n,U.stored(ls,rows),m) == returned(limit,ls,rows) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,2n),W.Long{limit},bound) :
    {pushed(5n,_,W.EmptyStack{},ls,rows,m) == returned(limit,ls,rows) : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),W.DirectSlice{p,S.count(xs),xs},input) :
    {at(7n,W.add64(limit,1n,_,ls,W.EmptyStack{},U.live(rows)),m) == returned(limit,ls,rows) : W.Flow}
  {==}

def keep(low:Nat,limit:Nat) -> Bool:
  Cmp.is_le(Z.compare(low,limit))

def tested(+low:Nat,+limit:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
           value:{W.get(ls,10n) == W.Long{low} : W.Slot},+bound:{W.get(ls,2n) == W.Long{limit} : W.Slot},
           input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}) ->
  {L.run(body(),U.stored(ls,rows),m) == before(limit,ls,rows,keep(low,limit)) : W.Flow}:
  +goal = before(limit,ls,rows,keep(low,limit))
  %Equal.sym(W.Slot,W.get(ls,10n),W.Long{low},value) :
    {pushed(1n,_,W.EmptyStack{},ls,rows,m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Long{limit},bound) :
    {pushed(2n,_,W.Push{W.Long{low},W.EmptyStack{}},ls,rows,m) == goal : W.Flow}
  %finish(limit,ls,rows,m,p,xs,bound,input) :
    {Bool.pick(W.Flow,keep(low,limit),W.Jump{0n,ls,U.live(rows)},at(4n,U.stored(ls,rows),m)) ==
     Bool.pick(W.Flow,keep(low,limit),W.Jump{0n,ls,U.live(rows)},_) : W.Flow}
  {==}

def complete(+low:Nat,+limit:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,+p:Nat,+xs:List<&2,Nat>,
             value:{W.get(ls,10n) == W.Long{low} : W.Slot},bound:{W.get(ls,2n) == W.Long{limit} : W.Slot},
             input:{W.get(ls,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}) ->
  {L.run(Q.cutoff(),U.stored(ls,rows),m) == after(limit,ls,rows,keep(low,limit)) : W.Flow}:
  +f = W.looped_within(body(),U.stored(ls,rows),m,3120n)
  +end = before(limit,ls,rows,keep(low,limit))
  Equal.trans(W.Flow,L.run(Q.cutoff(),U.stored(ls,rows),m),F.path(W.leave(end)),after(limit,ls,rows,keep(low,limit)),
    M.leave(f,end,m,tested(low,limit,ls,rows,m,p,xs,value,bound,input)),resolved(limit,ls,rows,keep(low,limit)))
