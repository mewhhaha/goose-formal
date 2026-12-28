import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DiagnosticSource.bend as U
import ./DiagnosticGrid.bend as D
import ./DiagnosticCode.bend as Q
import ./TripGrid.bend as A
import ./TripLoop.bend as T
import ./TripInitial.bend as I
import ./TripCaller.bend as C
import ./TripRestore.bend as R
import ./TripModelClock.bend as M
import ./TripBridge.bend as B
import ./TripSeedEntry.bend as H
import ./TripAnswer.bend as V
import ./TripOuterStage.bend as X

# An arbitrary final seed index is overwritten before entering the outer
# loop. Preserve the row limit, input pointers and frame throughout.
def after(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,limit:Nat,prior:W.Locals,i:Nat,ls:W.Locals) -> W.Locals:
  +loc = R.restore(H.slots(p,xs,q,ys,limit,prior),ls)
  A.ready(T.args(T.Seed{},i,H.bound(ys),p,xs,loc))

def begun(+xs:List<&2,Nat>,ls:W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{H.bound(xs)},W.SetAt{6n,W.Long{1n},ls}}

def loaded(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,ls:W.Locals) -> W.Locals:
  +left : W.Locals = W.SetAt{7n,W.DirectSlice{p,S.count(xs),xs},ls}
  +head : W.Locals = W.SetAt{26n,W.Pointer{p,xs},left}
  +mid : W.Locals = W.SetAt{7n,W.Long{S.count(xs)},head}
  +right : W.Locals = W.SetAt{8n,W.Packed{q,S.count(ys),ys},mid}
  +tail : W.Locals = W.SetAt{27n,W.Pointer{q,ys},right}
  W.SetAt{8n,W.Long{S.count(ys)},tail}

def body(cols:Nat) -> W.Code:
  +inner : W.Trips = W.Trip{cols,W.NoTrips{},W.Trip{66n,W.NoTrips{},W.NoTrips{}}}
  W.with_trips(Q.outer_loop(),32n,inner,W.NoCallee{})

def machine(rows:Nat,cols:Nat,ls:W.Locals,g:D.Grid,+m:Nat) -> W.Flow:
  +rounds = W.round_mark(32n,W.rounds_left(rows,32n,body(cols)))
  I.go(Q.answer(),W.leave(A.run(rounds,ls,g,m)),m)

def run(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  machine(1n+S.count(xs),1n+S.count(ys),loaded(p,xs,q,ys,ls),g,m)

def enter(+rows:Nat,+cols:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,
          +prior:W.Locals,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {B.finish(T.Seed{},H.tail(rows,cols),H.bound(ys),p,xs,H.slots(p,xs,q,ys,limit,prior),R.SweepDone{i,ls,g},m) ==
   Bool.pick(W.Flow,Cmp.is_ge(Z.compare(1n,H.bound(xs))),
     V.run(begun(xs,after(p,xs,q,ys,limit,prior,i,ls)),g,m),
     machine(rows,cols,loaded(p,xs,q,ys,begun(xs,after(p,xs,q,ys,limit,prior,i,ls))),g,m)) : W.Flow}:
  {==}

def model(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+d:Nat,+g:D.Grid,+m:Nat) -> S.Value:
  M.result(m,T.Seed{},H.args(xs,ys,limit,d),g)

def first(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+d:Nat,+g:D.Grid,+m:Nat) -> S.Value:
  X.one(m,S.count(xs),X.caller(xs,ys,limit,S.word(d)),U.table(D.prev2(g)),U.table(D.prev(g)),U.table(D.curr(g)),1n)

def row(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+d:Nat,+g:D.Grid,+m:Nat) ->
  {model(xs,ys,limit,d,g,m) ==
   S.choose(S.bit(Cmp.is_lt(Z.compare(1n,H.bound(xs)))),first(xs,ys,limit,d,g,m),U.get(S.count(ys),D.prev(g))) : S.Value}:
  X.opened(m,S.count(xs),X.caller(xs,ys,limit,S.word(d)),U.table(D.prev2(g)),U.table(D.prev(g)),U.table(D.curr(g)),1n)

def stable(+cmp:Cmp,+m:Nat,+short:W.Flow,+long:W.Flow,+source:S.Value,+cell:S.Value,+answer:S.Value,
           head:{source == S.choose(S.bit(Cmp.is_lt(cmp)),cell,answer) : S.Value},
           no:{C.returns(short,m) == answer : S.Value},yes:{C.returns(long,m) == source : S.Value}) ->
  {C.returns(Bool.pick(W.Flow,Cmp.is_ge(cmp),short,long),m) == source : S.Value}:
  match cmp:
    case LT{}: yes
    case EQ{}:
      Equal.trans(S.Value,C.returns(short,m),answer,source,no,Equal.sym(S.Value,source,answer,head))
    case GT{}:
      Equal.trans(S.Value,C.returns(short,m),answer,source,no,Equal.sym(S.Value,source,answer,head))

def close(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:Nat,+prior:W.Locals,
          +i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
          rounds:{C.returns(run(p,xs,q,ys,begun(xs,after(p,xs,q,ys,limit,prior,i,ls)),g,m),m) ==
                  model(xs,ys,limit,d,g,m) : S.Value}) ->
  {C.returns(B.finish(T.Seed{},H.tail(1n+S.count(xs),1n+S.count(ys)),H.bound(ys),p,xs,H.slots(p,xs,q,ys,limit,prior),R.SweepDone{i,ls,g},m),m) ==
   M.result(m,T.Seed{},H.args(xs,ys,limit,d),g) : S.Value}:
  +frame = begun(xs,after(p,xs,q,ys,limit,prior,i,ls))
  +short = V.run(frame,g,m)
  +long = machine(1n+S.count(xs),1n+S.count(ys),loaded(p,xs,q,ys,frame),g,m)
  +cmp = Z.compare(1n,H.bound(xs))
  +tail = H.tail(1n+S.count(xs),1n+S.count(ys))
  +slots = H.slots(p,xs,q,ys,limit,prior)
  +done = B.finish(T.Seed{},tail,H.bound(ys),p,xs,slots,R.SweepDone{i,ls,g},m)
  %Equal.sym(W.Flow,done,Bool.pick(W.Flow,Cmp.is_ge(cmp),short,long),
             enter(1n+S.count(xs),1n+S.count(ys),p,xs,q,ys,limit,prior,i,ls,g,m)) :
    {C.returns(_,m) == M.result(m,T.Seed{},H.args(xs,ys,limit,d),g) : S.Value}
  stable(cmp,m,short,long,model(xs,ys,limit,d,g,m),first(xs,ys,limit,d,g,m),U.get(S.count(ys),D.prev(g)),
         row(xs,ys,limit,d,g,m),V.complete(S.count(ys),frame,g,m,{==},{==},{==},{==}),rounds)
