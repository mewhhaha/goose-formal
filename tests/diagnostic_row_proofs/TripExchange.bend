import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as A
import ./TripAccess.bend as E
import ./TripBank.bend as B
import ./TripLoop.bend as T
import ./TripRestore.bend as R
import ./TripRelation.bend as L
import ./TripModelClock.bend as M
import ./TripCurrent.bend as C
import ./TripInnerState.bend as K
import ./TripSeedEntry.bend as H
import ./TripOuterStage.bend as X
import ./TripStanding.bend as N
import ./TripScanned.bend as G

# The source binds the returned pair before it tests the row minimum.
# Keep the pair itself and the two caller registers for the copy loop.
def pair(g:D.Grid,low:Nat) -> S.Value:
  S.apply(~S.pair,A.table(D.curr(g)),S.word(low))

def args(+env:List<&2,S.Value>,g:D.Grid,i:Nat,+low:Nat,ca:Nat,prior:Nat) -> List<&2,S.Value>:
  [E.at(0n,env),E.at(1n,env),E.at(2n,env),E.at(3n,env),E.at(4n,env),E.at(5n,env),S.word(i),E.at(6n,env),
    S.word(low),S.word(ca),S.word(prior),pair(g,low)]

def run(m:Nat,k:Nat,env:List<&2,S.Value>,+g:D.Grid,i:Nat,low:Nat,ca:Nat,prior:Nat,n:Nat) -> S.Value:
  M.run(m,T.Rotate{},k,args(env,g,i,low,ca,prior),g,0n,n)

def proceed(m:Nat,t:Nat,env:List<&2,S.Value>,i:Nat,g:D.Grid,rotated:S.Value) -> S.Value:
  X.proceed(m,t,env,A.table(D.curr(g)),S.word(N.sum(i)),rotated)

def branch(+m:Nat,t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,low:Nat,ca:Nat,prior:Nat,k:Nat,n:Nat) -> S.Value:
  proceed(m,t,env,i,g,run(m,k,env,g,i,low,ca,prior,n))

def exchange(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+low:Nat,+ca:Nat,+prior:Nat,+k:Nat,+n:Nat) ->
  {X.exchange(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)),i,
     S.word(low),S.word(ca),S.word(prior),pair(g,low),k,S.word(n)) ==
   branch(m,t,env,g,i,low,ca,prior,k,n) : S.Value}:
  {==}

def tested(+limit:Nat,low:Nat,no:S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_gt(Z.compare(low,limit))),S.word(N.sum(limit)),no)

def start(+m:Nat,+t:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
          +g:D.Grid,+i:Nat,+low:Nat,+ca:Nat,+prior:Nat) ->
  {X.choose(m,t,X.caller(xs,ys,limit,d),A.table(D.prev2(g)),A.table(D.prev(g)),i,
            S.word(ca),S.word(prior),pair(g,low)) ==
   tested(limit,low,branch(m,t,X.caller(xs,ys,limit,d),g,i,low,ca,prior,66n,B.cols(ys))) : S.Value}:
  +env = X.caller(xs,ys,limit,d)
  +end = B.cols(ys)
  +k = S.allowed(64n,S.word(limit))
  +answer = X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),pair(g,low))
  %H.counter(limit) : {answer == tested(limit,low,branch(m,t,env,g,i,low,ca,prior,_,end)) : S.Value}
  %exchange(m,t,env,g,i,low,ca,prior,k,end) : {answer == tested(limit,low,_) : S.Value}
  {==}

def projected(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+ca:Nat,+prior:Nat,+j:Nat,
              +low:Nat,+curr:W.WordWrites,+ls:W.Locals) ->
  {G.result(m,t,env,g,i,G.Scanned{ca,prior,K.CellDone{j,low,curr,ls}}) ==
   X.choose(m,t,env,A.table(D.prev2(K.replace(g,curr))),A.table(D.prev(K.replace(g,curr))),i,
            S.word(ca),S.word(prior),pair(K.replace(g,curr),low)) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def complete(+m:Nat,+t:Nat,+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,+g:D.Grid,+i:Nat,
             +ca:Nat,+prior:Nat,+j:Nat,+low:Nat,+curr:W.WordWrites,+ls:W.Locals) ->
  {G.result(m,t,X.caller(xs,ys,limit,d),g,i,G.Scanned{ca,prior,K.CellDone{j,low,curr,ls}}) ==
   tested(limit,low,branch(m,t,X.caller(xs,ys,limit,d),K.replace(g,curr),i,low,ca,prior,66n,B.cols(ys))) : S.Value}:
  +env = X.caller(xs,ys,limit,d)
  +here = K.replace(g,curr)
  Equal.trans(S.Value,G.result(m,t,env,g,i,G.Scanned{ca,prior,K.CellDone{j,low,curr,ls}}),
    X.choose(m,t,env,A.table(D.prev2(here)),A.table(D.prev(here)),i,S.word(ca),S.word(prior),pair(here,low)),
    tested(limit,low,branch(m,t,env,here,i,low,ca,prior,66n,B.cols(ys))),
    projected(m,t,env,g,i,ca,prior,j,low,curr,ls),start(m,t,xs,ys,limit,d,here,i,low,ca,prior))

def carried(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+limit:Nat,+slots:List<&2,S.Value>,
            +answer:W.Slot,+out:R.Finish,kept:C.Preserves(g,out)) ->
  {proceed(m,t,env,i,g,L.value(m,T.Rotate{},slots,out)) ==
   N.model(m,t,env,limit,i,N.copied(answer,out)) : S.Value}:
  match out:
    case R.SweepFault{}: {==}
    case R.SweepDone{j,ls,+here}:
      %Equal.sym(W.WordWrites,D.curr(here),D.curr(g),kept) : {proceed(m,t,env,i,g,M.result(m,T.Rotate{},slots,here)) ==
        X.invoke(m,t,env,A.table(D.prev2(here)),A.table(D.prev(here)),A.table(_),S.word(N.sum(i))) : S.Value}
      {==}
