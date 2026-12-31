import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripFlow.bend as L
import ./TripLoop.bend as T
import ./TripSweep.bend as P
import ./TripInitial.bend as I
import ./TripRestore.bend as R
import ./TripRelation.bend as B
import ./TripModelClock.bend as M
import ./TripCurrent.bend as C

def block(s:T.Stage,tail:W.Code) -> W.Code:
  W.Block{P.after(s,66n),tail}

def begin(counter:Nat,bound:Nat,body:W.Code) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Set{counter},W.Step{W.Get{5n},W.Step{W.Const64{1n},
    W.Step{W.Add64{},W.Step{W.Set{bound},body}}}}}}

def region(+s:T.Stage,tail:W.Code) -> W.Code:
  begin(T.counter(s),T.bound(s),block(s,tail))

def counter(s:T.Stage,ls:W.Locals) -> W.Locals:
  W.SetAt{T.counter(s),W.Long{0n},ls}

def entered(+s:T.Stage,ls:W.Locals,n:Nat) -> W.Locals:
  W.SetAt{T.bound(s),W.Long{n},counter(s,ls)}

def run(code:W.Code,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  F.path(A.run(code,ls,g,m))

def setup(+s:T.Stage,+tail:W.Code,+ls:W.Locals,+g:D.Grid,+m:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,
          len:{W.get(counter(s,ls),5n) == W.Long{n} : W.Slot},
          ptr:{W.get(counter(s,ls),0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}) ->
  {run(region(s,tail),ls,g,m) == run(block(s,tail),entered(s,ls,S.sum(64n,n,1n)),g,m) : W.Flow}:
  +loc = counter(s,ls)
  +dest = block(s,tail)
  +store : W.Code = W.Step{W.Set{T.bound(s)},dest}
  +code : W.Code = W.Step{W.Const64{1n},W.Step{W.Add64{},store}}
  +st = D.state(g)
  +out = run(dest,entered(s,ls,S.sum(64n,n,1n)),g,m)
  %Equal.sym(W.Slot,W.get(loc,5n),W.Long{n},len) :
    {I.go(code,W.push(_,loc,W.EmptyStack{},st),m) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(loc,0n),W.DirectSlice{p,S.count(xs),xs},ptr) :
    {I.go(store,W.add64(n,1n,_,loc,W.EmptyStack{},st),m) == out : W.Flow}
  {==}

# The round marker is where two histories agree if all live slots do.
def joined(+tail:W.Code,+ls:W.Locals,+actual:W.Locals,+g:D.Grid,+m:Nat,
           ok:{W.new_round(32n,ls) == W.new_round(32n,actual) : W.Locals}) ->
  {A.run(W.round_mark(32n,tail),ls,g,m) == A.run(W.round_mark(32n,tail),actual,g,m) : W.Flow}:
  %Equal.sym(W.Locals,W.new_round(32n,ls),W.new_round(32n,actual),ok) :
    {A.run(tail,_,g,m) == A.run(tail,W.new_round(32n,actual),g,m) : W.Flow}
  {==}

def standalone(+s:T.Stage,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {F.path(W.leave(A.run(P.after(s,66n),ls,g,m))) == F.path(A.run(P.lowered(s),ls,g,m)) : W.Flow}:
  +body = P.after(s,66n)
  +after = W.leave(A.run(body,ls,g,m))
  %Equal.sym(W.Code,P.lowered(s),W.Block{body,W.End{}},P.split(s)) :
    {F.path(after) == F.path(A.run(_,ls,g,m)) : W.Flow}
  %Equal.sym(W.Flow,W.looped_within(W.End{},after,m,3120n),after,
    L.ended(~W.round_start,10n,3120n,after,m)) :
    {F.path(after) == F.path(_) : W.Flow}
  {==}

def resume(+s:T.Stage,+tail:W.Code,+ls:W.Locals,+actual:W.Locals,+g:D.Grid,+m:Nat,+end:W.Flow,
           same:{W.new_round(32n,ls) == W.new_round(32n,actual) : W.Locals},
           done:{F.path(A.run(P.lowered(s),actual,g,m)) == end : W.Flow}) ->
  {run(block(s,tail),ls,g,m) == I.go(tail,end,m) : W.Flow}:
  +body = P.after(s,66n)
  +now = A.run(body,ls,g,m)
  +changed = A.run(body,actual,g,m)
  +raw = F.path(A.run(P.lowered(s),actual,g,m))
  %Equal.sym(W.Flow,now,changed,joined(W.rounds_left(66n,32n,T.loop(s)),ls,actual,g,m,same)) :
    {I.go(tail,W.leave(_),m) == I.go(tail,end,m) : W.Flow}
  L.exec(~W.round_start,10n,3120n,tail,W.leave(changed),m,end,
    Equal.trans(W.Flow,F.path(W.leave(changed)),raw,end,standalone(s,actual,g,m),done))

def finish(s:T.Stage,tail:W.Code,n:Nat,p:Nat,xs:List<&2,Nat>,slots:R.Saved,out:R.Finish,m:Nat) -> W.Flow:
  I.go(tail,R.execution(s,n,p,xs,slots,out),m)

def Continued(+s:T.Stage,+tail:W.Code,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+slots:R.Saved,+m:Nat,+env:List<&2,S.Value>,
              +g:D.Grid,+model:S.Value,+machine:W.Flow) -> Type:
  (&out:R.Finish ->
    C.Preserves(g,out) &
    ({model == B.value(m,s,env,out) : S.Value} & {machine == finish(s,tail,n,p,xs,slots,out,m) : W.Flow}))

def project(+s:T.Stage,+tail:W.Code,+ls:W.Locals,+actual:W.Locals,+g:D.Grid,+m:Nat,
            +n:Nat,+p:Nat,+xs:List<&2,Nat>,+env:List<&2,S.Value>,+source:S.Value,
            before:{run(region(s,tail),ls,g,m) == run(block(s,tail),entered(s,ls,n),g,m) : W.Flow},
            same:{W.new_round(32n,entered(s,ls,n)) == A.ready(T.args(s,0n,n,p,xs,actual)) : W.Locals},
            pair:B.Together(m,s,env,n,p,xs,R.saved(s,actual),g,source,
              F.path(A.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,actual)),g,m)))) ->
  Continued(s,tail,n,p,xs,R.saved(s,actual),m,env,g,source,run(region(s,tail),ls,g,m)):
  (+out,(kept,(model,machine))) = pair
  +dest = D.bases(T.args(s,0n,n,p,xs,actual))
  +entered_ls = entered(s,ls,n)
  +end = R.execution(s,n,p,xs,R.saved(s,actual),out)
  (out,(kept,(model,
    Equal.trans(W.Flow,run(region(s,tail),ls,g,m),run(block(s,tail),entered_ls,g,m),I.go(tail,end,m),
      before,resume(s,tail,entered_ls,dest,g,m,end,same,machine)))))

# Reconcile the endpoint before specializing the modular model to
# 66 trips. This keeps both descriptions of the model call identical.
def execute(+s:T.Stage,+tail:W.Code,+ls:W.Locals,+actual:W.Locals,+g:D.Grid,+m:Nat,
            +width:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+env:List<&2,S.Value>,
            size:{S.sum(64n,width,1n) == n : Nat},
            len:{W.get(counter(s,ls),5n) == W.Long{width} : W.Slot},
            ptr:{W.get(counter(s,ls),0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot},
            same:{W.new_round(32n,entered(s,ls,n)) == A.ready(T.args(s,0n,n,p,xs,actual)) : W.Locals}) ->
  Continued(s,tail,n,p,xs,R.saved(s,actual),m,env,g,M.run(m,s,66n,env,g,0n,n),run(region(s,tail),ls,g,m)):
  project(s,tail,ls,actual,g,m,n,p,xs,env,M.run(m,s,66n,env,g,0n,n),
    %size : {run(region(s,tail),ls,g,m) == run(block(s,tail),entered(s,ls,_),g,m) : W.Flow}
    setup(s,tail,ls,g,m,width,p,xs,len,ptr),same,B.complete(s,env,n,p,xs,actual,g,m))
