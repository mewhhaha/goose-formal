import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as Join
import ./DiagnosticGrid.bend as D
import ./TripLoad.bend as L
import ./TripJoin.bend as J
import ./TripLocals.bend as V
import ./TripHead.bend as H
import ./TripInnerHead.bend as I
import ./TripInnerState.bend as K
import ./TripPrepare.bend as P
import ./TripScanned.bend as G
import ./TripMeasured.bend as M
import ./TripOuterStage.bend as X
import ./TripStanding.bend as N
import ./TripDecision.bend as A
import ./TripExchange.bend as E
import ./TripBank.bend as B

# A single row either fails, cuts off without copying, or produces the
# next source invocation and the matching machine state for the backedge.
def split(+k:Nat) ->
  {H.row(k) == Join.emit(Join.prefix(M.code(k)),A.code()) : W.Code}:
  {==}

def run(k:Nat,i:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  F.path(H.enter(k,i,ls,g,m))

def tail(m:Nat,p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,i:Nat,g:D.Grid,out:G.Scan) -> W.Flow:
  L.run(A.code(),G.finish(p,xs,q,ys,limit,i,g,out),m)

def finish(+m:Nat,+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
           +i:Nat,+g:D.Grid,+out:G.Scan) ->
  N.Shared(m,t,X.caller(xs,ys,limit,d),p,xs,q,ys,limit,i,
    G.result(m,t,X.caller(xs,ys,limit,d),g,i,out),tail(m,p,xs,q,ys,limit,i,g,out)):
  match out:
    case G.MissingRow{}: (N.RowFault{},({==},{==}))
    case G.Scanned{ca,prior,K.CellFault{}}: (N.RowFault{},({==},{==}))
    case G.Scanned{+ca,+prior,K.CellDone{+j,+low,+curr,+ls}}:
      +env = X.caller(xs,ys,limit,d)
      +rows = K.replace(g,curr)
      +locals = I.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)
      +raw : G.Scan = G.Scanned{ca,prior,K.CellDone{j,low,curr,ls}}
      +model = E.tested(limit,low,E.branch(m,t,env,rows,i,low,ca,prior,66n,B.cols(ys)))
      +machine = A.run(locals,rows,m)
      A.transport(m,t,env,p,xs,q,ys,limit,i,G.result(m,t,env,g,i,raw),model,machine,machine,
        E.complete(m,t,xs,ys,limit,d,g,i,ca,prior,j,low,curr,ls),{==},
        A.complete(m,t,env,p,xs,q,ys,limit,i,j,low,ca,prior,ls,rows))

def append(+k:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+out:W.Flow,ok:{M.run(k,i,ls,g,m) == out : W.Flow}) ->
  {run(k,i,ls,g,m) == L.run(A.code(),out,m) : W.Flow}:
  %Equal.sym(W.Code,H.row(k),Join.emit(Join.prefix(M.code(k)),A.code()),split(k)) :
    {L.run(_,P.start(i,ls,g),m) == L.run(A.code(),out,m) : W.Flow}
  J.step(M.code(k),A.code(),P.start(i,ls,g),m,out,ok)

def project(+m:Nat,+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
            +i:Nat,+ls:W.Locals,+g:D.Grid,
            pair:G.Together(m,t,X.caller(xs,ys,limit,d),p,xs,q,ys,limit,i,H.initial(i,g),
              M.source(m,t,X.caller(xs,ys,limit,d),g,i),
              M.run(1n+S.count(ys),i,V.caller(p,xs,q,ys,limit,i,ls),g,m))) ->
  N.Shared(m,t,X.caller(xs,ys,limit,d),p,xs,q,ys,limit,i,M.source(m,t,X.caller(xs,ys,limit,d),g,i),
    run(1n+S.count(ys),i,V.caller(p,xs,q,ys,limit,i,ls),g,m)):
  (+out,(value,actual)) = pair
  +env = X.caller(xs,ys,limit,d)
  +base = V.caller(p,xs,q,ys,limit,i,ls)
  +rows = H.initial(i,g)
  +k : Nat = 1n+S.count(ys)
  A.transport(m,t,env,p,xs,q,ys,limit,i,
    M.source(m,t,env,g,i),G.result(m,t,env,rows,i,out),run(k,i,base,g,m),tail(m,p,xs,q,ys,limit,i,rows,out),
    value,append(k,i,base,g,m,G.finish(p,xs,q,ys,limit,i,rows,out),actual),finish(m,t,p,xs,q,ys,limit,d,i,rows,out))

def complete(+m:Nat,+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
             +i:Nat,+ls:W.Locals,+g:D.Grid) ->
  N.Shared(m,t,X.caller(xs,ys,limit,d),p,xs,q,ys,limit,i,M.source(m,t,X.caller(xs,ys,limit,d),g,i),
    run(1n+S.count(ys),i,V.caller(p,xs,q,ys,limit,i,ls),g,m)):
  project(m,t,p,xs,q,ys,limit,d,i,ls,g,M.complete(m,t,p,xs,q,ys,limit,d,i,ls,g))
