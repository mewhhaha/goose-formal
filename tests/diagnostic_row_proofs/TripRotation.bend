import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./TripLoop.bend as T
import ./TripGrid.bend as A
import ./TripRestore.bend as R
import ./TripRelation.bend as L
import ./TripBridge.bend as B
import ./TripInnerHead.bend as H
import ./TripBank.bend as V
import ./TripStanding.bend as N
import ./TripExchange.bend as E
import ./TripModelClock.bend as M

# W.behind inserts the final empty block when the rotation is the
# last statement of the outer body. It does not erase the local state.
def tail() -> W.Code:
  W.Block{W.End{},W.End{}}

def code() -> W.Code:
  B.region(T.Rotate{},tail())

# First open the branch with arbitrary fuel, before applying it to
# the concrete clock of the copy loop.
def opened(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+low:Nat,+ca:Nat,+prior:Nat,+k:Nat,+n:Nat) ->
  {E.branch(m,t,env,g,i,low,ca,prior,k,n) ==
   E.proceed(m,t,env,i,g,M.run(m,T.Rotate{},k,E.args(env,g,i,low,ca,prior),g,0n,n)) : S.Value}:
  {==}

def carried(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,
            +answer:W.Slot,+out:R.Finish,+m:Nat) ->
  {B.finish(T.Rotate{},tail(),V.cols(ys),p,xs,N.slots(p,xs,q,ys,limit,i,answer),out,m) ==
   N.actual(p,xs,q,ys,limit,i,N.copied(answer,out)) : W.Flow}:
  match out:
    case R.SweepFault{}: {==}
    case R.SweepDone{j,ls,g}: {==}

def entered(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
            +ca:Nat,+prior:Nat,+ls:W.Locals,+n:Nat) ->
  {W.new_round(32n,B.entered(T.Rotate{},H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),n)) ==
   A.ready(T.args(T.Rotate{},0n,n,p,xs,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls))) : W.Locals}:
  {==}

def project(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
            +limit:Nat,+i:Nat,+g:D.Grid,+key:W.Slot,+args:List<&2,S.Value>,+source:S.Value,+flow:W.Flow,+from:R.Saved,
            same:{from == N.slots(p,xs,q,ys,limit,i,key) : R.Saved},
            pair:B.Continued(T.Rotate{},tail(),V.cols(ys),p,xs,from,m,args,g,source,flow)) ->
  N.Shared(m,t,env,p,xs,q,ys,limit,i,E.proceed(m,t,env,i,g,source),flow):
  (+out,(kept,(model,machine))) = pair
  +s : T.Stage = T.Rotate{}
  +n = V.cols(ys)
  +slots = N.slots(p,xs,q,ys,limit,i,key)
  +target = N.copied(key,out)
  +end = B.finish(s,tail(),n,p,xs,slots,out,m)
  (target,(
    %Equal.sym(S.Value,source,L.value(m,s,args,out),model) :
      {E.proceed(m,t,env,i,g,_) == N.model(m,t,env,limit,i,target) : S.Value}
    E.carried(m,t,env,g,i,limit,args,key,out,kept),
    Equal.trans(W.Flow,flow,end,N.actual(p,xs,q,ys,limit,i,target),
      %same : {flow == B.finish(s,tail(),n,p,xs,_,out,m) : W.Flow}
      machine,carried(p,xs,q,ys,limit,i,key,out,m))))

def complete(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
             +limit:Nat,+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid) ->
  N.Shared(m,t,env,p,xs,q,ys,limit,i,E.branch(m,t,env,g,i,low,ca,prior,66n,V.cols(ys)),
    B.run(B.region(T.Rotate{},tail()),H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m)):
  +s : T.Stage = T.Rotate{}
  +n = V.cols(ys)
  +key = W.get(ls,3n)
  +locals = H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)
  +args = E.args(env,g,i,low,ca,prior)
  +source = M.run(m,s,66n,args,g,0n,n)
  +flow = B.run(B.region(s,tail()),locals,g,m)
  %Equal.sym(S.Value,E.branch(m,t,env,g,i,low,ca,prior,66n,n),E.proceed(m,t,env,i,g,source),
             opened(m,t,env,g,i,low,ca,prior,66n,n)) : N.Shared(m,t,env,p,xs,q,ys,limit,i,_,flow)
  project(m,t,env,p,xs,q,ys,limit,i,g,key,args,source,flow,R.saved(s,locals),
    N.kept(p,xs,q,ys,limit,i,j,low,ca,prior,ls),
    B.execute(s,tail(),locals,locals,g,m,S.count(ys),n,p,xs,args,{==},
      {==},{==},entered(p,xs,q,ys,limit,i,j,low,ca,prior,ls,n)))
