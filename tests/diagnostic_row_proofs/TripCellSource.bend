import Base
import ./Semantics.bend as S
import ./DiagnosticGrid.bend as D
import ./TripOffer.bend as O
import ./TripPending.bend as P
import ./TripOptions.bend as T
import ./TripCross.bend as X
import ./TripInnerModel.bend as I
import ./TripFee.bend as H
import ./TripPredecessors.bend as U

def fee(ca:Nat,cb:Nat) -> Nat:
  H.price(Nat.is_ne(ca,cb))

def swap(i:Nat,+j:Nat,ca:Nat,prior:Nat,cb:Nat,ys:List<&2,Nat>) -> Bool:
  X.enabled(i,2n+j,ca,prior,cb,I.byte(ys,j))

def selected(i:Nat,j:Nat,ca:Nat,prior:Nat,cb:Nat,ys:List<&2,Nat>,g:D.Grid,old:Nat) -> Nat:
  match j:
    case 0n: old
    case 1n++k: T.swapped(g,k,old,swap(i,k,ca,prior,cb,ys))

def cost(+i:Nat,+j:Nat,+ca:Nat,prior:Nat,+ys:List<&2,Nat>,+g:D.Grid) -> Nat:
  +cb = I.byte(ys,j)
  selected(i,j,ca,prior,cb,ys,g,U.third(j,g,fee(ca,cb)))

def test(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>) -> S.Value:
  +key = S.word(1n+j)
  X.guard(m,i,key,ca,prior,S.word(cb),I.read(m,ys,T.subtract(m,key,2n)))

def ready(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,
          valid:{Nat.is_lt(1n+j,S.count(ys)) == True{} : Bool}) ->
  {test(m,i,1n+j,ca,prior,cb,ys) == S.bit(swap(i,j,ca,prior,cb,ys)) : S.Value}:
  +k = S.word(2n+j)
  %Equal.sym(S.Value,I.read(m,ys,T.subtract(m,k,2n)),S.word(I.byte(ys,j)),I.older(m,ys,j,valid)) :
    {X.guard(m,i,k,ca,prior,S.word(cb),_) == S.bit(swap(i,j,ca,prior,cb,ys)) : S.Value}
  X.ready(m,i,2n+j,ca,prior,cb,I.byte(ys,j))

# On the first column the optional key would be the wrapped value
# of 1-2. Keep it abstract until the column is at least two.
def optional(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,key:S.Value) -> S.Value:
  X.guard(m,i,S.word(1n+j),ca,prior,S.word(cb),I.read(m,ys,key))

def extra(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+ys:List<&2,Nat>,+g:D.Grid,+old:Nat,+next:P.Pending,
          +key:S.Value,index:{key == T.subtract(m,S.word(1n+j),2n) : S.Value},
          valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},fit:{Nat.is_lt(j,65n) == True{} : Bool}) ->
  {T.extra(m,g,key,optional(m,i,j,ca,prior,cb,ys,key),S.word(old),next) ==
   P.saved(next,S.word(selected(i,j,ca,prior,cb,ys,g,old))) : S.Value}:
  match j:
    case 0n:
      %Equal.sym(S.Value,optional(m,i,0n,ca,prior,cb,ys,key),S.bit(False{}),
         X.short(m,i,ca,prior,S.word(cb),I.read(m,ys,key))) :
        {T.extra(m,g,key,_,S.word(old),next) == P.saved(next,S.word(old)) : S.Value}
      {==}
    case 1n++k:
      +v = T.subtract(m,S.word(2n+k),2n)
      +use = swap(i,k,ca,prior,cb,ys)
      +end = P.saved(next,S.word(T.swapped(g,k,old,use)))
      %Equal.sym(S.Value,key,v,index) :
        {T.extra(m,g,_,optional(m,i,1n+k,ca,prior,cb,ys,_),S.word(old),next) == end : S.Value}
      %Equal.sym(S.Value,test(m,i,1n+k,ca,prior,cb,ys),S.bit(use),ready(m,i,k,ca,prior,cb,ys,valid)) :
        {T.extra(m,g,v,_,S.word(old),next) == end : S.Value}
      T.finish(m,g,k,old,use,next,I.back(k,65n,fit))

def evaluated(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+next:P.Pending,
              valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},+inside:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {I.offered(m,ys,i,ca,prior,g,S.word(1n+j),S.word(I.byte(ys,j)),S.word(fee(ca,I.byte(ys,j))),next) ==
   P.saved(next,S.word(cost(i,j,ca,prior,ys,g))) : S.Value}:
  +cb = I.byte(ys,j)
  +by = fee(ca,cb)
  +start = I.offered(m,ys,i,ca,prior,g,S.word(1n+j),S.word(cb),S.word(by),next)
  +key = T.subtract(m,S.word(1n+j),2n)
  +gate = test(m,i,j,ca,prior,cb,ys)
  +x = U.third(j,g,by)
  +fit = I.back(j,65n,inside)
  Equal.trans(S.Value,start,T.extra(m,g,key,gate,S.word(x),next),P.saved(next,S.word(cost(i,j,ca,prior,ys,g))),
    T.evaluated(m,g,by,j,+v => T.extra(m,g,key,gate,v,next),fit,inside),
    extra(m,i,j,ca,prior,cb,ys,g,x,next,key,{==},valid,fit))

def issued(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+next:P.Pending,+cb:Nat) ->
  {I.charged(m,ys,i,ca,prior,g,S.word(1n+j),S.word(cb),next) ==
   I.offered(m,ys,i,ca,prior,g,S.word(1n+j),S.word(cb),S.word(fee(ca,cb)),next) : S.Value}:
  %Equal.sym(S.Value,O.charge(m,S.word(ca),S.word(cb)),S.word(fee(ca,cb)),O.fee(m,ca,cb)) :
    {S.bind(_,+v => I.offered(m,ys,i,ca,prior,g,S.word(1n+j),S.word(cb),v,next)) ==
     I.offered(m,ys,i,ca,prior,g,S.word(1n+j),S.word(cb),S.word(fee(ca,cb)),next) : S.Value}
  {==}

def opened(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+next:P.Pending,
           valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool}) ->
  {I.work(m,ys,i,ca,prior,g,S.word(1n+j),next) ==
   I.offered(m,ys,i,ca,prior,g,S.word(1n+j),S.word(I.byte(ys,j)),S.word(fee(ca,I.byte(ys,j))),next) : S.Value}:
  +cb = I.byte(ys,j)
  +key = S.word(1n+j)
  %Equal.sym(S.Value,I.read(m,ys,T.subtract(m,key,1n)),S.word(cb),I.prefix(m,ys,j,True{},valid)) :
    {S.bind(_,+v => I.charged(m,ys,i,ca,prior,g,key,v,next)) ==
     I.offered(m,ys,i,ca,prior,g,key,S.word(cb),S.word(fee(ca,cb)),next) : S.Value}
  issued(m,i,j,ca,prior,ys,g,next,cb)

def missing(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+next:P.Pending,
            bad:{Nat.is_lt(j,S.count(ys)) == False{} : Bool}) ->
  {I.work(m,ys,i,ca,prior,g,S.word(1n+j),next) == S.Fault{} : S.Value}:
  +key = S.word(1n+j)
  %Equal.sym(S.Value,I.read(m,ys,T.subtract(m,key,1n)),S.Fault{},I.prefix(m,ys,j,False{},bad)) :
    {S.bind(_,+v => I.charged(m,ys,i,ca,prior,g,key,v,next)) == S.Fault{} : S.Value}
  {==}

def outside(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+next:P.Pending,
            valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},bad:{Nat.is_lt(1n+j,65n) == False{} : Bool}) ->
  {I.work(m,ys,i,ca,prior,g,S.word(1n+j),next) == S.Fault{} : S.Value}:
  +cb = I.byte(ys,j)
  +by = S.word(fee(ca,cb))
  +key = S.word(1n+j)
  +old = T.subtract(m,key,2n)
  +gate = test(m,i,j,ca,prior,cb,ys)
  +start = I.work(m,ys,i,ca,prior,g,key,next)
  +done = I.offered(m,ys,i,ca,prior,g,key,S.word(cb),by,next)
  Equal.trans(S.Value,start,done,S.Fault{},opened(m,i,j,ca,prior,ys,g,next,valid),
    T.failed(m,g,T.subtract(m,key,1n),by,1n+j,+v => T.extra(m,g,old,gate,v,next),bad))

def complete(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+ys:List<&2,Nat>,+g:D.Grid,+next:P.Pending,
             +valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},inside:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {I.work(m,ys,i,ca,prior,g,S.word(1n+j),next) == P.saved(next,S.word(cost(i,j,ca,prior,ys,g))) : S.Value}:
  +cb = I.byte(ys,j)
  +by = S.word(fee(ca,cb))
  +key = S.word(1n+j)
  +start = I.work(m,ys,i,ca,prior,g,key,next)
  +done = I.offered(m,ys,i,ca,prior,g,key,S.word(cb),by,next)
  Equal.trans(S.Value,start,done,P.saved(next,S.word(cost(i,j,ca,prior,ys,g))),
    opened(m,i,j,ca,prior,ys,g,next,valid),evaluated(m,i,j,ca,prior,ys,g,next,valid,inside))
