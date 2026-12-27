import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripLoop.bend as T
import ./TripSweep.bend as P
import ./TripRestore.bend as R
import ./TripModelClock.bend as M
import ./TripCurrent.bend as C

# The changed grids come from one and the same sequence of writes.
# The result also describes the locals available at the continuation.
def value(m:Nat,s:T.Stage,env:List<&2,S.Value>,out:R.Finish) -> S.Value:
  match out:
    case R.SweepFault{}: S.Fault{}
    case R.SweepDone{i,ls,g}: M.result(m,s,env,g)

def aligned(+m:Nat,+s:T.Stage,+env:List<&2,S.Value>,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+slots:R.Saved,+out:R.Finish) ->
  {value(m,s,env,out) == M.read(m,s,env,R.execution(s,n,p,xs,slots,out)) : S.Value}:
  match out:
    case R.SweepFault{}: {==}
    case R.SweepDone{i,ls,+g}: M.project(m,s,env,g,T.args(s,i,n,p,xs,R.restore(slots,ls)))

def Together(+m:Nat,+s:T.Stage,+env:List<&2,S.Value>,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+slots:R.Saved,+g:D.Grid,
             +source:S.Value,+machine:W.Flow) -> Type:
  (&out:R.Finish ->
    C.Preserves(g,out) &
    ({source == value(m,s,env,out) : S.Value} & {machine == R.execution(s,n,p,xs,slots,out) : W.Flow}))

def pair(+m:Nat,+s:T.Stage,+env:List<&2,S.Value>,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+slots:R.Saved,+g:D.Grid,
         +source:S.Value,+machine:W.Flow,+out:R.Finish,eq:{source == M.read(m,s,env,machine) : S.Value},
         +done:{machine == R.execution(s,n,p,xs,slots,out) : W.Flow},kept:C.Preserves(g,out)) ->
  Together(m,s,env,n,p,xs,slots,g,source,machine):
  +end = R.execution(s,n,p,xs,slots,out)
  +expected = value(m,s,env,out)
  (out,(kept,(
    %Equal.sym(S.Value,source,M.read(m,s,env,machine),eq) : {_ == expected : S.Value}
    %Equal.sym(W.Flow,machine,end,done) : {M.read(m,s,env,_) == expected : S.Value}
    Equal.sym(S.Value,expected,M.read(m,s,env,end),aligned(m,s,env,n,p,xs,slots,out)),done)))

def complete(+s:T.Stage,+env:List<&2,S.Value>,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  Together(m,s,env,n,p,xs,R.saved(s,ls),g,M.run(m,s,66n,env,g,0n,n),
    F.path(A.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m))):
  pair(m,s,env,n,p,xs,R.saved(s,ls),g,M.run(m,s,66n,env,g,0n,n),
    F.path(A.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m)),R.finish(66n,s,0n,n,p,xs,ls,g),
    M.complete(s,env,n,p,xs,ls,g,m),R.complete(s,n,p,xs,ls,g,m),C.complete(66n,s,0n,n,p,xs,ls,g))
