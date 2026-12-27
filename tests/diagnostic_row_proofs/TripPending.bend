import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Modular.bend as M
import ./DiagnosticSource.bend as A
import ./DiagnosticGrid.bend as D
import ./TripAccess.bend as E
import ./TripBank.bend as B
import ./TripOffer.bend as O
import ./TripRetain.bend as R
import ./TripNumbers.bend as N

# Keep the six row histories. Only the current row changes before
# the minimum cutoff test and the range-copy loop.
def updated(g:D.Grid,j:Nat,v:Nat) -> D.Grid:
  match g:
    case D.Rows{a,b,c,x,y,z}: D.Rows{a,b,W.WordAt{Nat.mul(j,8n),v,c},x,y,z}

def invoke(+m:Nat,fuel:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,i:Nat,ca:Nat,prior:Nat,
           a:S.Value,b:S.Value,c:S.Value,j:S.Value,minimum:S.Value) -> S.Value:
  M.loop0_1(m,fuel,E.at(0n,env),S.view(ys),E.at(2n,env),E.at(3n,env),E.at(4n,env),E.at(5n,env),
    a,b,c,S.word(i),E.at(6n,env),minimum,S.word(ca),S.word(prior),j,S.word(B.cols(ys)))

def run(m:Nat,fuel:Nat,env:List<&2,S.Value>,ys:List<&2,Nat>,i:Nat,ca:Nat,prior:Nat,
        +g:D.Grid,j:S.Value,minimum:Nat) -> S.Value:
  invoke(m,fuel,env,ys,i,ca,prior,A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)),j,S.word(minimum))

def turn(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
         +g:D.Grid,c:S.Value,+j:S.Value,+minimum:S.Value) -> S.Value:
  S.bind(c,+row => S.bind(minimum,+best =>
    invoke(m,fuel,env,ys,i,ca,prior,A.table(D.prev2(g)),A.table(D.prev(g)),row,j,best)))

type Pending is Data:
  CellRest{m:Nat,fuel:Nat,env:List<&2,S.Value>,ys:List<&2,Nat>,i:Nat,ca:Nat,prior:Nat,g:D.Grid,j:S.Value,minimum:Nat}

def write(g:D.Grid,j:S.Value,v:S.Value) -> S.Value:
  S.apply(~S.revise,A.table(D.curr(g)),S.apply(~S.pair,j,S.apply(~S.pair,S.word(0n),v)))

def saved(rest:Pending,+v:S.Value) -> S.Value:
  match rest:
    case CellRest{+m,fuel,env,ys,i,ca,prior,+g,+j,minimum}:
      turn(m,fuel,env,ys,i,ca,prior,g,write(g,j,v),O.add(m,j,S.word(1n)),O.offered(m,v,S.word(minimum)))

def recorded(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,+g:D.Grid,
             +j:Nat,+v:Nat,+key:S.Value,+low:Nat) ->
  {turn(m,fuel,env,ys,i,ca,prior,g,A.table(D.curr(updated(g,j,v))),key,S.word(low)) ==
   run(m,fuel,env,ys,i,ca,prior,updated(g,j,v),key,low) : S.Value}:
  match g:
    case D.Rows{a,b,c,x,y,z}: {==}

def seal(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,+g:D.Grid,
         +j:Nat,+low:Nat,+v:Nat,+key:S.Value,+next:Nat,
         changed:{write(g,S.word(j),S.word(v)) == A.table(D.curr(updated(g,j,v))) : S.Value},
         increment:{O.add(m,S.word(j),S.word(1n)) == key : S.Value},
         taken:{O.offered(m,S.word(v),S.word(low)) == S.word(next) : S.Value}) ->
  {saved(CellRest{m,fuel,env,ys,i,ca,prior,g,S.word(j),low},S.word(v)) ==
   run(m,fuel,env,ys,i,ca,prior,updated(g,j,v),key,next) : S.Value}:
  +goal = run(m,fuel,env,ys,i,ca,prior,updated(g,j,v),key,next)
  +out = A.table(D.curr(updated(g,j,v)))
  +inc = O.add(m,S.word(j),S.word(1n))
  +best = O.offered(m,S.word(v),S.word(low))
  %Equal.sym(S.Value,write(g,S.word(j),S.word(v)),out,changed) :
    {turn(m,fuel,env,ys,i,ca,prior,g,_,inc,best) == goal : S.Value}
  %Equal.sym(S.Value,inc,key,increment) :
    {turn(m,fuel,env,ys,i,ca,prior,g,out,_,best) == goal : S.Value}
  %Equal.sym(S.Value,best,S.word(next),taken) :
    {turn(m,fuel,env,ys,i,ca,prior,g,out,key,_) == goal : S.Value}
  recorded(m,fuel,env,ys,i,ca,prior,g,j,v,key,next)

def store(+g:D.Grid,+j:Nat,+v:Nat,fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {write(g,S.word(j),S.word(v)) == A.table(D.curr(updated(g,j,v))) : S.Value}:
  match g:
    case D.Rows{a,b,+c,x,y,z}: A.write(j,c,v,fit)

def increment(+m:Nat,+j:Nat,fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {O.add(m,S.word(j),S.word(1n)) == S.word(1n+j) : S.Value}:
  %N.increment(j,fit) : {O.add(m,S.word(j),S.word(1n)) == S.word(_) : S.Value}
  {==}

def complete(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,+g:D.Grid,
             +j:Nat,+low:Nat,+v:Nat,+fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {saved(CellRest{m,fuel,env,ys,i,ca,prior,g,S.word(j),low},S.word(v)) ==
   run(m,fuel,env,ys,i,ca,prior,updated(g,j,v),S.word(1n+j),R.least(low,v)) : S.Value}:
  seal(m,fuel,env,ys,i,ca,prior,g,j,low,v,S.word(1n+j),R.least(low,v),
    store(g,j,v,fit),increment(m,j,fit),O.choose(m,S.word(v),low,v,{==}))
