import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as U
import ./TripGrid.bend as A
import ./TripLoop.bend as T
import ./TripRestore.bend as R
import ./TripInnerHead.bend as H
import ./TripBank.bend as B
import ./TripCutoff.bend as C
import ./TripOuterStage.bend as X

# A row can trap, return the cutoff value, or finish both copies.
# Keep the locals of the selected path so the outer induction can
# inspect the actual index, pointers and frame restoration operands.
type RowEnd is Data:
  RowFault{}
  Cut{j:Nat,low:Nat,ca:Nat,prior:Nat,ls:W.Locals,g:D.Grid}
  Copied{result:W.Slot,j:Nat,ls:W.Locals,g:D.Grid}

def slots(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,i:Nat,result:W.Slot) -> R.Saved:
  +other : R.Extra = R.During{W.Long{i},W.Long{S.count(xs)},W.Long{S.count(ys)},W.Pointer{p,xs},W.Pointer{q,ys}}
  R.Keep{W.Packed{q,S.count(ys),ys},W.Long{limit},result,W.Long{B.cols(xs)},W.Long{S.count(ys)},
         W.Frame{0n},W.Saved{},other}

def loaded(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,i:Nat,
           result:W.Slot,j:Nat,ls:W.Locals) -> W.Locals:
  +locals = R.restore(slots(p,xs,q,ys,limit,i,result),ls)
  A.ready(T.args(T.Rotate{},j,B.cols(ys),p,xs,locals))

def kept(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
         +ca:Nat,+prior:Nat,+ls:W.Locals) ->
  {R.saved(T.Rotate{},H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)) ==
   slots(p,xs,q,ys,limit,i,W.get(ls,3n)) : R.Saved}:
  {==}

def actual(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,+limit:Nat,i:Nat,out:RowEnd) -> W.Flow:
  match out:
    case RowFault{}: W.Trap{}
    case Cut{j,low,ca,prior,ls,g}:
      W.Jump{3n,C.saved(limit,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)),D.state(g)}
    case Copied{result,j,ls,g}: W.Run{loaded(p,xs,q,ys,limit,i,result,j,ls),W.EmptyStack{},D.state(g)}

def sum(i:Nat) -> Nat:
  S.sum(64n,i,1n)

def step(m:Nat,t:Nat,env:List<&2,S.Value>,i:Nat,+g:D.Grid) -> S.Value:
  X.invoke(m,t,env,U.table(D.prev2(g)),U.table(D.prev(g)),U.table(D.curr(g)),S.word(sum(i)))

def model(m:Nat,t:Nat,env:List<&2,S.Value>,limit:Nat,i:Nat,out:RowEnd) -> S.Value:
  match out:
    case RowFault{}: S.Fault{}
    case Cut{j,low,ca,prior,ls,g}: S.word(sum(limit))
    case Copied{result,j,ls,g}: step(m,t,env,i,g)

def copied(result:W.Slot,out:R.Finish) -> RowEnd:
  match out:
    case R.SweepFault{}: RowFault{}
    case R.SweepDone{j,ls,g}: Copied{result,j,ls,g}

def Shared(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
           +limit:Nat,+i:Nat,+source:S.Value,+machine:W.Flow) -> Type:
  (&out:RowEnd ->
    {source == model(m,t,env,limit,i,out) : S.Value} & {machine == actual(p,xs,q,ys,limit,i,out) : W.Flow})
