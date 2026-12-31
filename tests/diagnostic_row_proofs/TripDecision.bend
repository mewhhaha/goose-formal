import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as Join
import ./DiagnosticGrid.bend as D
import ./DiagnosticCode.bend as Q
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripJoin.bend as J
import ./TripCopy.bend as P
import ./TripBank.bend as B
import ./TripInnerHead.bend as H
import ./TripCutoff.bend as C
import ./TripStanding.bend as N
import ./TripExchange.bend as E
import ./TripRotation.bend as X
import ./TripBridge.bend as V
import ./TripLoop.bend as T

def code() -> W.Code:
  Join.emit(Join.prefix(Q.cutoff()),X.code())

def run(ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(code(),U.stored(ls,P.rows(g)),m)

def after(limit:Nat,ls:W.Locals,g:D.Grid,m:Nat,keep:Bool) -> W.Flow:
  L.run(X.code(),C.after(limit,ls,P.rows(g),keep),m)

def checked(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
            +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {run(H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m) ==
   after(limit,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m,C.keep(low,limit)) : W.Flow}:
  +base = H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)
  +rows = P.rows(g)
  J.step(Q.cutoff(),X.code(),U.stored(base,rows),m,C.after(limit,base,rows,C.keep(low,limit)),
    C.complete(low,limit,base,rows,m,p,xs,{==},{==},{==}))

def kept(+limit:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {after(limit,ls,g,m,True{}) == V.run(V.region(T.Rotate{},X.tail()),ls,g,m) : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def returned(+limit:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {after(limit,ls,g,m,False{}) == W.Jump{3n,C.saved(limit,ls),D.state(g)} : W.Flow}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def transport(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
              +limit:Nat,+i:Nat,+x:S.Value,+y:S.Value,+a:W.Flow,+b:W.Flow,
              left:{x == y : S.Value},right:{a == b : W.Flow},end:N.Shared(m,t,env,p,xs,q,ys,limit,i,y,b)) ->
  N.Shared(m,t,env,p,xs,q,ys,limit,i,x,a):
  (+out,(source,machine)) = end
  (out,(
    Equal.trans(S.Value,x,y,N.model(m,t,env,limit,i,out),left,source),
    Equal.trans(W.Flow,a,b,N.actual(p,xs,q,ys,limit,i,out),right,machine)))

def rotation(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
             +limit:Nat,+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid) ->
  N.Shared(m,t,env,p,xs,q,ys,limit,i,E.branch(m,t,env,g,i,low,ca,prior,66n,B.cols(ys)),
    after(limit,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m,True{})):
  +base = H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)
  +v = E.branch(m,t,env,g,i,low,ca,prior,66n,B.cols(ys))
  transport(m,t,env,p,xs,q,ys,limit,i,v,v,after(limit,base,g,m,True{}),V.run(V.region(T.Rotate{},X.tail()),base,g,m),
    {==},kept(limit,base,g,m),X.complete(m,t,env,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g))

def select(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
           +limit:Nat,+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+cmp:Cmp,+copy:S.Value,
           keep:N.Shared(m,t,env,p,xs,q,ys,limit,i,copy,
             after(limit,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m,True{}))) ->
  N.Shared(m,t,env,p,xs,q,ys,limit,i,S.choose(S.bit(Cmp.is_gt(cmp)),S.word(N.sum(limit)),copy),
    after(limit,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m,Cmp.is_le(cmp))):
  match cmp:
    case LT{}: keep
    case EQ{}: keep
    case GT{}:
      (N.Cut{j,low,ca,prior,ls,g},
        ({==},returned(limit,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m)))

def complete(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
             +limit:Nat,+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid) ->
  N.Shared(m,t,env,p,xs,q,ys,limit,i,E.tested(limit,low,E.branch(m,t,env,g,i,low,ca,prior,66n,B.cols(ys))),
    run(H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m)):
  +base = H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)
  +copy = E.branch(m,t,env,g,i,low,ca,prior,66n,B.cols(ys))
  +v = E.tested(limit,low,copy)
  transport(m,t,env,p,xs,q,ys,limit,i,v,v,run(base,g,m),after(limit,base,g,m,C.keep(low,limit)),
    {==},checked(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m),
    select(m,t,env,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,Z.compare(low,limit),copy,
      rotation(m,t,env,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)))
