import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripMinimum.bend as A
import ./TripCopy.bend as P
import ./TripBank.bend as B
import ./TripPending.bend as J
import ./TripInnerHead.bend as H
import ./TripInnerState.bend as K
import ./TripInnerMachine.bend as M
import ./TripInnerSource.bend as T

# Select exactly the scheduled inner block. Later code consumes the
# histories of both the final comparison and the last useful write.
def lowered(k:Nat) -> W.Code:
  +body = Q.select(Q.outer(),46n,1n)
  +trips : W.Trips = W.Trip{k,W.NoTrips{},W.NoTrips{}}
  Q.select(W.with_trips(body,32n,trips,W.NoCallee{}),0n,1n)

def split(+k:Nat) ->
  {lowered(k) == W.Block{M.after(k),W.End{}} : W.Code}:
  {==}

def machine(k:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(lowered(k),U.stored(ls,P.rows(g)),m)

def execution(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,i:Nat,
              ca:Nat,prior:Nat,g:D.Grid,out:K.CellEnd) -> W.Flow:
  F.path(W.leave(K.decode(p,xs,q,ys,limit,i,ca,prior,g,out)))

def finish(+k:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+out:W.Flow,
           done:{M.run(k,W.new_round(32n,ls),g,m) == out : W.Flow}) ->
  {machine(k,ls,g,m) == F.path(W.leave(out)) : W.Flow}:
  +start = U.stored(ls,P.rows(g))
  %Equal.sym(W.Code,lowered(k),W.Block{M.after(k),W.End{}},split(k)) :
    {L.run(_,start,m) == F.path(W.leave(out)) : W.Flow}
  A.leave(W.looped_within(M.after(k),start,m,3120n),out,m,done)

def compiled(+k:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,
             +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
             ok:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n,i,ca,prior)) : W.Locals}) ->
  {machine(k,ls,g,m) ==
   execution(p,xs,q,ys,limit,i,ca,prior,g,K.clock(k,p,xs,q,ys,limit,i,0n,i,ca,prior,ls,g)) : W.Flow}:
  +bank = B.cell(p,xs,q,ys,limit,i,1n,i,ca,prior)
  +out = K.clock(k,p,xs,q,ys,limit,i,0n,i,ca,prior,ls,g)
  +flow = K.decode(p,xs,q,ys,limit,i,ca,prior,g,out)
  finish(k,ls,g,m,flow,
    %Equal.sym(W.Locals,W.new_round(32n,ls),H.ready(p,xs,q,ys,limit,i,0n,i,ca,prior,ls),B.reset(ls,bank,ok)) :
      {M.run(k,_,g,m) == flow : W.Flow}
    M.repeat(k,p,xs,q,ys,limit,i,0n,i,ca,prior,ls,g,m))

def Together(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ca:Nat,+prior:Nat,
             +g:D.Grid,+source:S.Value,+actual:W.Flow) -> Type:
  (&out:K.CellEnd ->
    {source == K.result(out) : S.Value} & {actual == execution(p,xs,q,ys,limit,i,ca,prior,g,out) : W.Flow})

def complete(+k:Nat,+m:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
             +limit:Nat,+i:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,
             ok:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n,i,ca,prior)) : W.Locals}) ->
  Together(p,xs,q,ys,limit,i,ca,prior,g,
    J.run(m,k,env,ys,i,ca,prior,g,S.word(1n),i),machine(k,ls,g,m)):
  (K.clock(k,p,xs,q,ys,limit,i,0n,i,ca,prior,ls,g),(
    T.repeat(k,m,env,p,xs,q,ys,limit,i,0n,i,ca,prior,ls,g),
    compiled(k,p,xs,q,ys,limit,i,ca,prior,ls,g,m,ok)))
