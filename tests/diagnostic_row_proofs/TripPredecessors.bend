import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./DiagnosticCode.bend as Q
import ./TripLoad.bend as L
import ./TripBank.bend as B
import ./TripJoin.bend as J
import ./TripMinimum.bend as M
import ./TripRetain.bend as R
import ./TripCopy.bend as C
import ./TripUp.bend as V

# Column j is the zero-based character index. The active loop
# register holds j+1. Both conditional candidates read column j.
def both() -> W.Code:
  Q.select(Q.inner(),45n,2n)

def prior(j:Nat,g:D.Grid) -> Nat:
  V.cost(1n+j,g)

def left(j:Nat,g:D.Grid) -> Nat:
  Cells.candidate(Rows.Curr{},j,g,1n)

def diagonal(j:Nat,g:D.Grid,cost:Nat) -> Nat:
  Cells.candidate(Rows.Prev{},j,g,cost)

def second(+j:Nat,+g:D.Grid) -> Nat:
  R.least(prior(j,g),left(j,g))

def third(+j:Nat,+g:D.Grid,cost:Nat) -> Nat:
  R.least(second(j,g),diagonal(j,g,cost))

def step(+j:Nat,+g:D.Grid,ls:W.Locals) -> W.Locals:
  M.updated(Rows.Curr{},j,left(j,g),prior(j,g),ls)

def steps(+j:Nat,+g:D.Grid,cost:Nat,ls:W.Locals) -> W.Locals:
  M.updated(Rows.Prev{},j,diagonal(j,g,cost),second(j,g),step(j,g,ls))

def reference(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,
              low:Nat,ca:Nat,previous:Nat,cb:Nat,cost:Nat) -> W.Locals:
  R.record(1n+j,cost,cb,B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,previous))

def first(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,
          +low:Nat,+ca:Nat,+previous:Nat,+cb:Nat,+cost:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
          +ok:{R.before(ls) == reference(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost) : W.Locals},
          term:{W.get(ls,15n) == W.Long{prior(j,g)} : W.Slot},
          fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(Q.left(),U.stored(ls,C.rows(g)),m) == U.stored(step(j,g,ls),C.rows(g)) : W.Flow}:
  +ref = reference(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost)
  M.complete(Rows.Curr{},j,g,prior(j,g),1n,p,xs,ls,m,R.read(ls,ref,0n,ok),R.read(ls,ref,25n,ok),
    R.read(ls,ref,13n,ok),{==},term,fit)

def next(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,
         +low:Nat,+ca:Nat,+previous:Nat,+cb:Nat,+cost:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
         +ok:{R.before(ls) == reference(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost) : W.Locals},
         term:{W.get(ls,15n) == W.Long{second(j,g)} : W.Slot},
         fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(Q.diagonal(),U.stored(ls,C.rows(g)),m) ==
   U.stored(M.updated(Rows.Prev{},j,diagonal(j,g,cost),second(j,g),ls),C.rows(g)) : W.Flow}:
  +ref = reference(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost)
  M.complete(Rows.Prev{},j,g,second(j,g),cost,p,xs,ls,m,R.read(ls,ref,0n,ok),R.read(ls,ref,24n,ok),
    R.read(ls,ref,13n,ok),R.read(ls,ref,14n,ok),term,fit)

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,
             +low:Nat,+ca:Nat,+previous:Nat,+cb:Nat,+cost:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             +ok:{R.before(ls) == reference(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost) : W.Locals},
             +term:{W.get(ls,15n) == W.Long{prior(j,g)} : W.Slot},
             +fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {L.run(both(),U.stored(ls,C.rows(g)),m) == U.stored(steps(j,g,cost,ls),C.rows(g)) : W.Flow}:
  +ref = reference(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost)
  +a = U.stored(ls,C.rows(g))
  +b = U.stored(step(j,g,ls),C.rows(g))
  +c = U.stored(steps(j,g,cost,ls),C.rows(g))
  Equal.trans(W.Flow,L.run(both(),a,m),L.run(Q.diagonal(),b,m),c,
    J.step(Q.left(),Q.diagonal(),a,m,b,first(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost,ls,g,m,ok,term,fit)),
    next(p,xs,q,ys,limit,i,j,low,ca,previous,cb,cost,step(j,g,ls),g,m,
      R.retained(Rows.Curr{},j,ls,left(j,g),prior(j,g),ref,ok),
      R.value(Rows.Curr{},j,ls,left(j,g),prior(j,g),term),fit))

def saved(+j:Nat,+g:D.Grid,+cost:Nat,+ls:W.Locals,+ref:W.Locals,ok:{R.before(ls) == ref : W.Locals}) ->
  {R.before(steps(j,g,cost,ls)) == ref : W.Locals}:
  R.retained(Rows.Prev{},j,step(j,g,ls),diagonal(j,g,cost),second(j,g),ref,
    R.retained(Rows.Curr{},j,ls,left(j,g),prior(j,g),ref,ok))

def price(+j:Nat,+g:D.Grid,+cost:Nat,+ls:W.Locals,term:{W.get(ls,15n) == W.Long{prior(j,g)} : W.Slot}) ->
  {W.get(steps(j,g,cost,ls),15n) == W.Long{third(j,g,cost)} : W.Slot}:
  R.value(Rows.Prev{},j,step(j,g,ls),diagonal(j,g,cost),second(j,g),
    R.value(Rows.Curr{},j,ls,left(j,g),prior(j,g),term))
