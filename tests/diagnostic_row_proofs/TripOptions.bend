import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Semantics.bend as S
import ./DiagnosticSource.bend as A
import ./DiagnosticGrid.bend as D
import ./TripOffer.bend as O
import ./TripPredecessors.bend as U
import ./TripPending.bend as P
import ./TripRetain.bend as R

# Factor the three unconditional candidates around their common
# continuation. This keeps the column guard visible in the fault case.
def third(+m:Nat,g:D.Grid,key:S.Value,cost:S.Value,old:S.Value,next:@+v:S.Value -> S.Value) -> S.Value:
  S.bind(O.offered(m,O.amount(m,A.table(D.prev(g)),key,cost),old),next)

def second(+m:Nat,+g:D.Grid,+key:S.Value,+cost:S.Value,old:S.Value,next:@+v:S.Value -> S.Value) -> S.Value:
  S.bind(O.offered(m,O.amount(m,A.table(D.curr(g)),key,S.word(1n)),old),+v => third(m,g,key,cost,v,next))

def first(+m:Nat,+g:D.Grid,+key:S.Value,+cost:S.Value,j:S.Value,next:@+v:S.Value -> S.Value) -> S.Value:
  S.bind(O.amount(m,A.table(D.prev(g)),j,S.word(1n)),+v => second(m,g,key,cost,v,next))

def subtract(m:Nat,j:S.Value,n:Nat) -> S.Value:
  S.calculate(S.Minus{},False{},S.Modulo{m},j,S.word(n))

def failed(+m:Nat,+g:D.Grid,+key:S.Value,+cost:S.Value,+j:Nat,next:@+v:S.Value -> S.Value,
           bad:{Nat.is_lt(j,65n) == False{} : Bool}) ->
  {first(m,g,key,cost,S.word(j),next) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,O.amount(m,A.table(D.prev(g)),S.word(j),S.word(1n)),S.Fault{},O.outside(m,j,g,bad)) :
    {S.bind(_,+x => second(m,g,key,cost,x,next)) == S.Fault{} : S.Value}
  {==}

def evaluated(+m:Nat,+g:D.Grid,+cost:Nat,+j:Nat,next:@+v:S.Value -> S.Value,
              +fit:{Nat.is_lt(j,65n) == True{} : Bool},inside:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {first(m,g,subtract(m,S.word(1n+j),1n),S.word(cost),S.word(1n+j),next) == next(S.word(U.third(j,g,cost))) : S.Value}:
  +key = subtract(m,S.word(1n+j),1n)
  +a = U.prior(j,g)
  +b = U.second(j,g)
  +c = U.third(j,g,cost)
  +last = next(S.word(c))
  %Equal.sym(S.Value,O.amount(m,A.table(D.prev(g)),S.word(1n+j),S.word(1n)),S.word(a),O.first(m,1n+j,g,inside)) :
    {S.bind(_,+v => second(m,g,key,S.word(cost),v,next)) == last : S.Value}
  %Equal.sym(S.Value,O.offered(m,O.candidate(m,Rows.Curr{},j,g,1n),S.word(a)),S.word(b),
             O.accept(m,Rows.Curr{},j,g,1n,a,fit)) :
    {S.bind(_,+v => third(m,g,key,S.word(cost),v,next)) == last : S.Value}
  %Equal.sym(S.Value,O.offered(m,O.candidate(m,Rows.Prev{},j,g,cost),S.word(b)),S.word(c),
             O.accept(m,Rows.Prev{},j,g,cost,b,fit)) :
    {S.bind(_,next) == last : S.Value}
  {==}

def extra(+m:Nat,g:D.Grid,key:S.Value,swap:S.Value,+old:S.Value,+next:P.Pending) -> S.Value:
  +v = O.amount(m,A.table(D.prev2(g)),key,S.word(1n))
  S.choose(swap,S.bind(O.offered(m,v,old),+x => P.saved(next,x)),P.saved(next,old))

def taken(+v:Nat,+old:Nat,+next:P.Pending,+test:Bool) ->
  {S.choose(S.bit(test),P.saved(next,S.word(v)),P.saved(next,S.word(old))) ==
   P.saved(next,S.word(Bool.pick(Nat,test,v,old))) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def swapped(+g:D.Grid,+j:Nat,+old:Nat,test:Bool) -> Nat:
  Bool.pick(Nat,test,R.least(old,Cells.candidate(Rows.Prev2{},j,g,1n)),old)

def finish(+m:Nat,+g:D.Grid,+j:Nat,+old:Nat,+test:Bool,+next:P.Pending,
           fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {extra(m,g,subtract(m,S.word(2n+j),2n),S.bit(test),S.word(old),next) ==
   P.saved(next,S.word(swapped(g,j,old,test))) : S.Value}:
  +v = R.least(old,Cells.candidate(Rows.Prev2{},j,g,1n))
  %Equal.sym(S.Value,O.offered(m,O.candidate(m,Rows.Prev2{},j,g,1n),S.word(old)),S.word(v),
             O.accept(m,Rows.Prev2{},j,g,1n,old,fit)) :
    {S.choose(S.bit(test),S.bind(_,+x => P.saved(next,x)),P.saved(next,S.word(old))) ==
     P.saved(next,S.word(swapped(g,j,old,test))) : S.Value}
  taken(v,old,next,test)
