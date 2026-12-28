import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./DiagnosticSource.bend as U
import ./DiagnosticZero.bend as Z
import ./DiagnosticGrid.bend as D
import ./DiagnosticCode.bend as Q
import ./TripGrid.bend as A
import ./TripLoop.bend as T
import ./TripInitial.bend as I
import ./TripCaller.bend as C
import ./TripGuard.bend as G
import ./TripRestore.bend as R
import ./TripRelation.bend as L
import ./TripModelClock.bend as M
import ./TripBridge.bend as B

def tail(rows:Nat,cols:Nat) -> W.Code:
  +trips : W.Trips = W.Trip{rows,W.Trip{cols,W.NoTrips{},W.Trip{66n,W.NoTrips{},W.NoTrips{}}},W.NoTrips{}}
  W.with_trips(Q.select(Q.body(),124n,20n),32n,trips,W.NoCallee{})

def split(+rows:Nat,+cols:Nat) ->
  {I.phase(rows,cols) == B.region(T.Seed{},tail(rows,cols)) : W.Code}:
  {==}

def materialize(+source:W.Locals,ls:W.Locals) -> W.Locals:
  W.SetAt{0n,W.get(source,0n),W.SetAt{1n,W.get(source,1n),W.SetAt{2n,W.get(source,2n),
    W.SetAt{3n,W.get(source,3n),W.SetAt{4n,W.get(source,4n),W.SetAt{5n,W.get(source,5n),
    W.SetAt{21n,W.get(source,21n),W.SetAt{22n,W.get(source,22n),W.SetAt{23n,W.get(source,23n),
    W.SetAt{24n,W.get(source,24n),W.SetAt{25n,W.get(source,25n),ls}}}}}}}}}}}

def actual(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,ls:W.Locals) -> W.Locals:
  materialize(C.expected(p,xs,q,ys,limit),ls)

def ready(ls:W.Locals,n:Nat) -> W.Locals:
  W.new_round(32n,B.entered(T.Seed{},ls,n))

def snapshot(+ls:W.Locals,+n:Nat) ->
  {ready(ls,n) == ready(materialize(C.slots(ls),ls),n) : W.Locals}:
  {==}

def prepared(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+ls:W.Locals,+n:Nat,
             ok:{C.slots(ls) == C.expected(p,xs,q,ys,limit) : W.Locals}) ->
  {ready(ls,n) == A.ready(T.args(T.Seed{},0n,n,p,xs,actual(p,xs,q,ys,limit,ls))) : W.Locals}:
  %Equal.sym(W.Locals,ready(ls,n),ready(materialize(C.slots(ls),ls),n),snapshot(ls,n)) :
    {_ == A.ready(T.args(T.Seed{},0n,n,p,xs,actual(p,xs,q,ys,limit,ls))) : W.Locals}
  %Equal.sym(W.Locals,C.slots(ls),C.expected(p,xs,q,ys,limit),ok) :
    {ready(materialize(_,ls),n) == A.ready(T.args(T.Seed{},0n,n,p,xs,actual(p,xs,q,ys,limit,ls))) : W.Locals}
  {==}

def args(+xs:List<&2,Nat>,+ys:List<&2,Nat>,limit:Nat,d:Nat) -> List<&2,S.Value>:
  [S.view(xs),S.view(ys),S.word(limit),S.word(S.count(xs)),S.word(S.count(ys)),S.word(d)]

def bound(ys:List<&2,Nat>) -> Nat:
  S.sum(64n,S.count(ys),1n)

def counter(limit:Nat) -> {S.allowed(64n,S.word(limit)) == 66n : Nat}:
  match limit:
    case 0n: {==}
    case 1n+n: {==}

def seed(m:Nat,env:List<&2,S.Value>,n:Nat,k:Nat,+table:S.Value) -> S.Value:
  M.model(m,T.Seed{},k,env,table,table,table,S.word(0n),n)
def fresh(+m:Nat,+env:List<&2,S.Value>,+n:Nat,+t:Nat,+k:Nat) ->
  {M.run(m,T.Seed{},t,env,C.grids(k),0n,n) == seed(m,env,n,t,U.table(W.AllZero{})) : S.Value}:
  %Equal.sym(S.Value,U.table(I.zeros(k)),U.table(W.AllZero{}),Z.reset(k)) :
    {seed(m,env,n,t,_) == seed(m,env,n,t,U.table(W.AllZero{})) : S.Value}
  {==}

def source(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+d:Nat,+m:Nat,+k:Nat) ->
  {G.rows(xs,ys,limit,S.word(d),m) == M.run(m,T.Seed{},66n,args(xs,ys,limit,d),C.grids(k),0n,bound(ys)) : S.Value}:
  +left = G.rows(xs,ys,limit,S.word(d),m)
  +env = args(xs,ys,limit,d)
  +n = bound(ys)
  +t = S.allowed(64n,S.word(limit))
  %counter(limit) : {left == M.run(m,T.Seed{},_,env,C.grids(k),0n,n) : S.Value}
  %Equal.sym(S.Value,M.run(m,T.Seed{},t,env,C.grids(k),0n,n),seed(m,env,n,t,U.table(W.AllZero{})),fresh(m,env,n,t,k)) : {left == _ : S.Value}
  {==}


def first(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+ls:W.Locals,
          ok:{C.slots(ls) == C.expected(p,xs,q,ys,limit) : W.Locals}) ->
  {W.get(B.counter(T.Seed{},ls),0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}:
  %Equal.sym(W.Locals,C.slots(ls),C.expected(p,xs,q,ys,limit),ok) :
    {W.get(_,0n) == W.DirectSlice{p,S.count(xs),xs} : W.Slot}
  {==}

def width(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+ls:W.Locals,
          ok:{C.slots(ls) == C.expected(p,xs,q,ys,limit) : W.Locals}) ->
  {W.get(B.counter(T.Seed{},ls),5n) == W.Long{S.count(ys)} : W.Slot}:
  %Equal.sym(W.Locals,C.slots(ls),C.expected(p,xs,q,ys,limit),ok) :
    {W.get(_,5n) == W.Long{S.count(ys)} : W.Slot}
  {==}

def slots(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,ls:W.Locals) -> R.Saved:
  R.saved(T.Seed{},actual(p,xs,q,ys,limit,ls))

def Outer(+tail:W.Code,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+saved:R.Saved,+m:Nat,+env:List<&2,S.Value>) -> Type:
  @+i:Nat -> @+ls:W.Locals -> @+g:D.Grid ->
  {C.returns(B.finish(T.Seed{},tail,n,p,xs,saved,R.SweepDone{i,ls,g},m),m) ==
   M.result(m,T.Seed{},env,g) : S.Value}

def resume(+rows:Nat,+cols:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+saved:R.Saved,+m:Nat,+env:List<&2,S.Value>,
           +out:R.Finish,outer:Outer(tail(rows,cols),n,p,xs,saved,m,env)) ->
  {C.returns(B.finish(T.Seed{},tail(rows,cols),n,p,xs,saved,out,m),m) ==
   L.value(m,T.Seed{},env,out) : S.Value}:
  match out:
    case R.SweepFault{}: {==}
    case R.SweepDone{i,ls,g}: outer(i,ls,g)

def use(+rows:Nat,+cols:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+saved:R.Saved,+m:Nat,+env:List<&2,S.Value>,+g:D.Grid,
        +result:S.Value,+model:S.Value,+machine:W.Flow,link:{result == model : S.Value},
        pair:B.Continued(T.Seed{},tail(rows,cols),n,p,xs,saved,m,env,g,model,machine),
        outer:Outer(tail(rows,cols),n,p,xs,saved,m,env)) ->
  {C.returns(machine,m) == result : S.Value}:
  (+out,(kept,(model_ok,machine_ok))) = pair
  %Equal.sym(S.Value,result,model,link) : {C.returns(machine,m) == _ : S.Value}
  %Equal.sym(S.Value,model,L.value(m,T.Seed{},env,out),model_ok) :
    {C.returns(machine,m) == _ : S.Value}
  %Equal.sym(W.Flow,machine,B.finish(T.Seed{},tail(rows,cols),n,p,xs,saved,out,m),machine_ok) :
    {C.returns(_,m) == L.value(m,T.Seed{},env,out) : S.Value}
  resume(rows,cols,n,p,xs,saved,m,env,out,outer)

def stage(+code:W.Code,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {C.stage(code,ls,g,m) == C.returns(B.run(code,ls,g,m),m) : S.Value}:
  {==}

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+ls:W.Locals,+d:Nat,+k:Nat,+m:Nat,
             +ok:{C.slots(ls) == C.expected(p,xs,q,ys,limit) : W.Locals},
             outer:Outer(tail(1n+S.count(xs),1n+S.count(ys)),bound(ys),p,xs,slots(p,xs,q,ys,limit,ls),m,
                         args(xs,ys,limit,d))) ->
  {C.stage(C.phase(xs,ys),ls,C.grids(k),m) == G.rows(xs,ys,limit,S.word(d),m) : S.Value}:
  +a : Nat = 1n+S.count(xs)
  +b : Nat = 1n+S.count(ys)
  +s : T.Stage = T.Seed{}
  +rest = tail(a,b)
  +env = args(xs,ys,limit,d)
  +g = C.grids(k)
  +n = bound(ys)
  +saved = slots(p,xs,q,ys,limit,ls)
  %Equal.sym(W.Code,I.phase(a,b),B.region(s,rest),split(a,b)) :
    {C.stage(_,ls,g,m) == G.rows(xs,ys,limit,S.word(d),m) : S.Value}
  %Equal.sym(S.Value,C.stage(B.region(s,rest),ls,g,m),C.returns(B.run(B.region(s,rest),ls,g,m),m),
    stage(B.region(s,rest),ls,g,m)) : {_ == G.rows(xs,ys,limit,S.word(d),m) : S.Value}
  use(a,b,n,p,xs,saved,m,env,g,G.rows(xs,ys,limit,S.word(d),m),M.run(m,s,66n,env,g,0n,n),
      B.run(B.region(s,rest),ls,g,m),source(xs,ys,limit,d,m,k),
      B.execute(s,rest,ls,actual(p,xs,q,ys,limit,ls),g,m,S.count(ys),n,p,xs,env,{==},
        width(p,xs,q,ys,limit,ls,ok),first(p,xs,q,ys,limit,ls,ok),prepared(p,xs,q,ys,limit,ls,n,ok)),outer)
