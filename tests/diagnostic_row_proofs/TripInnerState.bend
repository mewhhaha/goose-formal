import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./DiagnosticSource.bend as A
import ./TripCopy.bend as P
import ./TripRetain.bend as R
import ./TripInnerHead.bend as H
import ./TripInnerModel.bend as I
import ./TripCellSource.bend as X
import ./TripCell.bend as C

# Only curr can change during the inner loop. Record it directly
# along with the terminating index, minimum and machine history.
type CellEnd is Data:
  CellFault{}
  CellDone{j:Nat,low:Nat,curr:W.WordWrites,ls:W.Locals}

def result(out:CellEnd) -> S.Value:
  match out:
    case CellFault{}: S.Fault{}
    case CellDone{j,low,curr,ls}: S.apply(~S.pair,A.table(curr),S.word(low))

def replace(g:D.Grid,curr:W.WordWrites) -> D.Grid:
  match g:
    case D.Rows{a,b,c,x,y,z}: D.Rows{a,b,curr,x,y,z}

def decode(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,i:Nat,ca:Nat,prior:Nat,g:D.Grid,out:CellEnd) -> W.Flow:
  match out:
    case CellFault{}: W.Trap{}
    case CellDone{j,low,curr,ls}:
      W.Jump{0n,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),U.live(P.rows(replace(g,curr)))}

def ended(j:Nat,low:Nat,ls:W.Locals,g:D.Grid) -> CellEnd:
  CellDone{j,low,D.curr(g),ls}

def observed(+j:Nat,+low:Nat,+ls:W.Locals,+g:D.Grid) ->
  {I.result(g,low) == result(ended(j,low,ls,g)) : S.Value}:
  {==}

def stop(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
         +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid) ->
  {W.Jump{0n,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),U.live(P.rows(g))} ==
   decode(p,xs,q,ys,limit,i,ca,prior,g,ended(j,low,ls,g)) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def stable(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,
           +ca:Nat,+prior:Nat,+g:D.Grid,+out:CellEnd) ->
  {decode(p,xs,q,ys,limit,i,ca,prior,C.updated(i,j,ca,prior,ys,g),out) ==
   decode(p,xs,q,ys,limit,i,ca,prior,g,out) : W.Flow}:
  match g out:
    case D.Rows{a,b,c,x,y,z} CellFault{}: {==}
    case D.Rows{a,b,c,x,y,z} CellDone{k,low,curr,ls}: {==}

def choose(stop:Bool,valid:Bool,inside:Bool,done:CellEnd,next:CellEnd) -> CellEnd:
  Bool.pick(CellEnd,stop,done,Bool.pick(CellEnd,valid,Bool.pick(CellEnd,inside,next,CellFault{}),CellFault{}))

def minimum(+i:Nat,+j:Nat,low:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid) -> Nat:
  R.least(low,X.cost(i,j,ca,prior,ys,g))

def saved(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
          +ca:Nat,+prior:Nat,ls:W.Locals,g:D.Grid) -> W.Locals:
  H.saved(i,j,low,ca,prior,ys,g,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls))

def clock(k:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
          +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid) -> CellEnd:
  match k:
    case 0n: CellFault{}
    case 1n+t:
      +next = clock(t,p,xs,q,ys,limit,i,1n+j,minimum(i,j,low,ca,prior,ys,g),ca,prior,
        saved(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g),C.updated(i,j,ca,prior,ys,g))
      choose(H.stop(j,ys),Nat.is_lt(j,S.count(ys)),Nat.is_lt(1n+j,65n),ended(j,low,ls,g),next)
