import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticSource.bend as U
import ./DiagnosticGrid.bend as D
import ./TripRetain.bend as R
import ./TripFee.bend as H
import ./TripUp.bend as V
import ./TripAccess.bend as M

def offered(+m:Nat,+candidate:S.Value,+old:S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Modulo{m},candidate,old),candidate,old)

def selected(+cmp:Cmp,+best:Nat,+v:Nat) ->
  {S.choose(S.bit(Cmp.is_lt(cmp)),S.word(v),S.word(best)) ==
   S.word(Bool.pick(Nat,Cmp.is_ge(cmp),best,v)) : S.Value}:
  match cmp:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def choose(+m:Nat,+candidate:S.Value,+best:Nat,+v:Nat,eq:{candidate == S.word(v) : S.Value}) ->
  {offered(m,candidate,S.word(best)) == S.word(R.least(best,v)) : S.Value}:
  %Equal.sym(S.Value,candidate,S.word(v),eq) : {offered(m,_,S.word(best)) == S.word(R.least(best,v)) : S.Value}
  selected(Z.compare(v,best),best,v)

def add(+m:Nat,x:S.Value,amount:S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Modulo{m},x,amount)

def cell(row:S.Value,key:S.Value) -> S.Value:
  S.apply(~S.column,row,S.apply(~S.pair,key,S.word(0n)))

def amount(+m:Nat,row:S.Value,key:S.Value,by:S.Value) -> S.Value:
  add(m,cell(row,key),by)

def loaded(+m:Nat,+i:Nat,+cells:W.WordWrites,+v:Nat,fit:{Nat.is_lt(i,65n) == True{} : Bool}) ->
  {amount(m,U.table(cells),S.word(i),S.word(v)) == S.word(S.sum(64n,W.word_value(Nat.mul(i,8n),cells),v)) : S.Value}:
  +x = W.word_value(Nat.mul(i,8n),cells)
  %Equal.sym(S.Value,U.get(i,cells),S.word(x),U.read(i,cells,fit)) :
    {add(m,_,S.word(v)) == S.word(S.sum(64n,x,v)) : S.Value}
  {==}

def first(+m:Nat,+j:Nat,+g:D.Grid,fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {amount(m,U.table(D.prev(g)),S.word(j),S.word(1n)) == S.word(V.cost(j,g)) : S.Value}:
  loaded(m,j,D.prev(g),1n,fit)

def outside(+m:Nat,+j:Nat,+g:D.Grid,bad:{Nat.is_lt(j,65n) == False{} : Bool}) ->
  {amount(m,U.table(D.prev(g)),S.word(j),S.word(1n)) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,U.get(j,D.prev(g)),S.Fault{},M.absent(j,D.prev(g),bad)) :
    {add(m,_,S.word(1n)) == S.Fault{} : S.Value}
  {==}

def candidate(+m:Nat,+r:Rows.Row,+j:Nat,g:D.Grid,cost:Nat) -> S.Value:
  amount(m,U.table(Rows.history(r,g)),S.word(Cells.slot(r,j)),S.word(Cells.price(r,cost)))

def price(+m:Nat,+r:Rows.Row,+j:Nat,+g:D.Grid,+cost:Nat,fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {candidate(m,r,j,g,cost) == S.word(Cells.candidate(r,j,g,cost)) : S.Value}:
  %Equal.sym(Nat,Cells.slot(r,j),j,Cells.predecessor(r,j)) :
    {amount(m,U.table(Rows.history(r,g)),S.word(_),S.word(Cells.price(r,cost))) ==
     S.word(Cells.candidate(r,j,g,cost)) : S.Value}
  loaded(m,j,Rows.history(r,g),Cells.price(r,cost),fit)

def accept(+m:Nat,+r:Rows.Row,+j:Nat,+g:D.Grid,+cost:Nat,+best:Nat,fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {offered(m,candidate(m,r,j,g,cost),S.word(best)) == S.word(R.least(best,Cells.candidate(r,j,g,cost))) : S.Value}:
  choose(m,candidate(m,r,j,g,cost),best,Cells.candidate(r,j,g,cost),price(m,r,j,g,cost,fit))

def charge(+m:Nat,a:S.Value,b:S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Modulo{m},a,b),S.word(0n),S.word(1n))

def decision(+cmp:Cmp) ->
  {S.choose(S.bit(Cmp.is_eq(cmp)),S.word(0n),S.word(1n)) == S.word(H.price(Bool.not(Cmp.is_eq(cmp)))) : S.Value}:
  match cmp:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def fee(+m:Nat,+a:Nat,+b:Nat) ->
  {charge(m,S.word(a),S.word(b)) == S.word(H.price(Nat.is_ne(a,b))) : S.Value}:
  decision(Nat.cmp(a,b))
