import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Modular.bend as M
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as A
import ./TripBank.bend as B
import ./TripOffer.bend as O
import ./TripPending.bend as P
import ./TripOptions.bend as T
import ./TripCross.bend as X
import ./TripLower.bend as L
import ./TripRead.bend as U
import ./DistanceCells.bend as H

# The source loop can fail on the current byte or on the preceding
# row. An older-byte read occurs only after both dimension tests.
def read(m:Nat,ys:List<&2,Nat>,index:S.Value) -> S.Value:
  M.fn89451(m,S.apply(~S.index,S.view(ys),index))

def offered(+m:Nat,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,+g:D.Grid,+j:S.Value,
            +cb:S.Value,cost:S.Value,+next:P.Pending) -> S.Value:
  +older = T.subtract(m,j,2n)
  +gate = X.guard(m,i,j,ca,prior,cb,read(m,ys,older))
  T.first(m,g,T.subtract(m,j,1n),cost,j,+v => T.extra(m,g,older,gate,v,next))

def charged(+m:Nat,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,+g:D.Grid,+j:S.Value,
            +cb:S.Value,+next:P.Pending) -> S.Value:
  S.bind(O.charge(m,S.word(ca),cb),+cost => offered(m,ys,i,ca,prior,g,j,cb,cost,next))

def work(+m:Nat,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,+g:D.Grid,+j:S.Value,+next:P.Pending) -> S.Value:
  S.bind(read(m,ys,T.subtract(m,j,1n)),+cb => charged(m,ys,i,ca,prior,g,j,cb,next))

def result(g:D.Grid,low:Nat) -> S.Value:
  S.apply(~S.pair,A.table(D.curr(g)),S.word(low))

def condition(m:Nat,j:S.Value,ys:List<&2,Nat>) -> S.Value:
  S.binary(S.SignedLt{},S.Modulo{m},j,S.word(B.cols(ys)))

def opened(+m:Nat,+fuel:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
           +g:D.Grid,+j:S.Value,+low:Nat) ->
  {P.run(m,1n+fuel,env,ys,i,ca,prior,g,j,low) ==
   S.choose(condition(m,j,ys),work(m,ys,i,ca,prior,g,j,P.CellRest{m,fuel,env,ys,i,ca,prior,g,j,low}),result(g,low)) : S.Value}:
  {==}

def byte(+ys:List<&2,Nat>,+j:Nat) -> Nat:
  L.value(W.byte(ys,j))

def prefix(+m:Nat,+ys:List<&2,Nat>,+j:Nat,+valid:Bool,ok:{Nat.is_lt(j,S.count(ys)) == valid : Bool}) ->
  {read(m,ys,T.subtract(m,S.word(1n+j),1n)) == Bool.pick(S.Value,valid,S.word(byte(ys,j)),S.Fault{}) : S.Value}:
  %Equal.sym(Nat,Cells.slot(Rows.Prev{},j),j,Cells.predecessor(Rows.Prev{},j)) :
    {U.source(ys,_,m) == Bool.pick(S.Value,valid,S.word(byte(ys,j)),S.Fault{}) : S.Value}
  U.read(ys,j,m,valid,ok)

def back(+j:Nat,+n:Nat,fit:{Nat.is_lt(1n+j,n) == True{} : Bool}) ->
  {Nat.is_lt(j,n) == True{} : Bool}:
  match n:
    case 0n: H.fail({Nat.is_lt(j,0n) == True{} : Bool},fit)
    case 1n+k: H.small(j,k,fit)

def older(+m:Nat,+ys:List<&2,Nat>,+j:Nat,ok:{Nat.is_lt(1n+j,S.count(ys)) == True{} : Bool}) ->
  {read(m,ys,T.subtract(m,S.word(2n+j),2n)) == S.word(byte(ys,j)) : S.Value}:
  %Equal.sym(Nat,Cells.slot(Rows.Prev2{},j),j,Cells.predecessor(Rows.Prev2{},j)) :
    {U.source(ys,_,m) == S.word(byte(ys,j)) : S.Value}
  U.read(ys,j,m,True{},back(j,S.count(ys),ok))
