import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Modular.bend as M
import ./TripAccess.bend as E
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as A
import ./TripLoad.bend as L
import ./TripInnerState.bend as K
import ./TripInnerRelation.bend as R
import ./TripPrepare.bend as P
import ./TripText.bend as T
import ./TripPair.bend as U
import ./TripBank.bend as B
import ./TripPending.bend as F
import ./TripOuterStage.bend as X

# A failure reading a row character is distinct from a failure charged
# to a column. Both prevent entry to the cutoff and rotation code.
type Scan is Data:
  MissingRow{}
  Scanned{ca:Nat,prior:Nat,inner:K.CellEnd}

def result(m:Nat,t:Nat,env:List<&2,S.Value>,+g:D.Grid,i:Nat,out:Scan) -> S.Value:
  match out:
    case MissingRow{}: S.Fault{}
    case Scanned{ca,prior,inner}:
      X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),K.result(inner))

def finish(p:Nat,xs:List<&2,Nat>,q:Nat,ys:List<&2,Nat>,limit:Nat,i:Nat,g:D.Grid,out:Scan) -> W.Flow:
  match out:
    case MissingRow{}: W.Trap{}
    case Scanned{ca,prior,inner}: R.execution(p,xs,q,ys,limit,i,ca,prior,g,inner)

def Together(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,
             +i:Nat,+g:D.Grid,+model:S.Value,+actual:W.Flow) -> Type:
  (&out:Scan ->
    {model == result(m,t,env,g,i,out) : S.Value} & {actual == finish(p,xs,q,ys,limit,i,g,out) : W.Flow})

def take(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,v:U.Letters) -> S.Value:
  T.next(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),S.Table{A.row(65n,0n,D.curr(g))},i,v)

def run(+ys:List<&2,Nat>,v:U.Letters,g:D.Grid,m:Nat) -> W.Flow:
  L.run(R.lowered(1n+S.count(ys)),P.ready(ys,v,g),m)

def chose(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+ca:Nat,+prior:Nat,+x:S.Value,+inner:K.CellEnd,
          eq:{x == K.result(inner) : S.Value}) ->
  {X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),x) ==
   result(m,t,env,g,i,Scanned{ca,prior,inner}) : S.Value}:
  %eq : {X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),x) ==
         X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),_) : S.Value}
  {==}

def project(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
            +limit:Nat,+i:Nat,+ca:Nat,+prior:Nat,+g:D.Grid,+answer:S.Value,+actual:W.Flow,
            +before:S.Value,+flow:W.Flow,
            start:{before == X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),answer) : S.Value},
            enter:{flow == actual : W.Flow},
            pair:R.Together(p,xs,q,ys,limit,i,ca,prior,g,answer,actual)) ->
  Together(m,t,env,p,xs,q,ys,limit,i,g,before,flow):
  (+out,(source,machine)) = pair
  +v = X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),answer)
  +end : Scan = Scanned{ca,prior,out}
  (end,(
    Equal.trans(S.Value,before,v,result(m,t,env,g,i,end),start,chose(m,t,env,g,i,ca,prior,answer,out,source)),
    Equal.trans(W.Flow,flow,actual,finish(p,xs,q,ys,limit,i,g,end),enter,machine)))

# Keep the visit count abstract while aligning the slice and bound.
# The caller supplies both slots and the actual count definitionally.
def raw(+m:Nat,k:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,ca:Nat,prior:Nat,ys:S.Value,end:S.Value) -> S.Value:
  M.loop0_1(m,k,E.at(0n,env),ys,E.at(2n,env),E.at(3n,env),E.at(4n,env),E.at(5n,env),
    A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)),S.word(i),E.at(6n,env),S.word(i),S.word(ca),S.word(prior),S.word(1n),end)

def arguments(+m:Nat,+k:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,
              second:{E.at(1n,env) == S.view(ys) : S.Value},
              width:{X.next(m,E.at(4n,env)) == S.word(B.cols(ys)) : S.Value}) ->
  {raw(m,k,env,g,i,ca,prior,E.at(1n,env),X.next(m,E.at(4n,env))) ==
   F.run(m,k,env,ys,i,ca,prior,g,S.word(1n),i) : S.Value}:
  +goal = F.run(m,k,env,ys,i,ca,prior,g,S.word(1n),i)
  %Equal.sym(S.Value,E.at(1n,env),S.view(ys),second) :
    {raw(m,k,env,g,i,ca,prior,_,X.next(m,E.at(4n,env))) == goal : S.Value}
  %Equal.sym(S.Value,X.next(m,E.at(4n,env)),S.word(B.cols(ys)),width) :
    {raw(m,k,env,g,i,ca,prior,S.view(ys),_) == goal : S.Value}
  {==}

def started(+m:Nat,+t:Nat,+k:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+ca:Nat,+prior:Nat,
            +ys:List<&2,Nat>,+ls:W.Locals,
            second:{E.at(1n,env) == S.view(ys) : S.Value},
            width:{X.next(m,E.at(4n,env)) == S.word(B.cols(ys)) : S.Value},
            visits:{S.visits(E.at(1n,env)) == k : Nat}) ->
  {take(m,t,env,g,i,U.LettersAt{ca,prior,ls}) ==
   X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),
     F.run(m,k,env,ys,i,ca,prior,g,S.word(1n),i)) : S.Value}:
  +before = take(m,t,env,g,i,U.LettersAt{ca,prior,ls})
  +steps = S.visits(E.at(1n,env))
  %visits :
    {before == X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),
      F.run(m,_,env,ys,i,ca,prior,g,S.word(1n),i)) : S.Value}
  %arguments(m,steps,env,g,i,ca,prior,ys,second,width) :
    {before == X.choose(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),i,S.word(ca),S.word(prior),_) : S.Value}
  {==}

def complete(+m:Nat,+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
             +i:Nat,+g:D.Grid,+v:U.Letters,ok:U.Aligned(p,xs,q,ys,limit,i,v)) ->
  Together(m,t,X.caller(xs,ys,limit,d),p,xs,q,ys,limit,i,g,
    take(m,t,X.caller(xs,ys,limit,d),g,i,v),run(ys,v,g,m)):
  match v:
    case U.Invalid{}: (MissingRow{},({==},{==}))
    case U.LettersAt{+ca,+prior,+ls}:
      +env = X.caller(xs,ys,limit,d)
      +k : Nat = 1n+S.count(ys)
      +answer = F.run(m,k,env,ys,i,ca,prior,g,S.word(1n),i)
      +base = U.setup(B.cols(ys),ls)
      +letters : U.Letters = U.LettersAt{ca,prior,ls}
      project(m,t,env,p,xs,q,ys,limit,i,ca,prior,g,answer,R.machine(k,base,g,m),
        take(m,t,env,g,i,letters),run(ys,letters,g,m),
        started(m,t,k,env,g,i,ca,prior,ys,ls,{==},{==},{==}),{==},
        R.complete(k,m,env,p,xs,q,ys,limit,i,ca,prior,base,g,ok))
