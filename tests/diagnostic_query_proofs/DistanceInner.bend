import Base
import ./Semantics.bend as S
import ./DistanceCells.bend as C
import ./DistanceIndex.bend as I
import ./DistanceCandidate.bend as P
import ./DistanceChoice.bend as T
import ./DistanceCell.bend as E
import ./DistanceLetter.bend as L
import ./DistanceSave.bend as U

def run(fuel: Nat,env: List<&2,S.Value>,ys: List<&2,Nat>,i: Nat,ca: Nat,prior: Nat,
        a: List<&2,List<&2,Nat>>,b: List<&2,List<&2,Nat>>,c: List<&2,List<&2,Nat>>,j: S.Value,minimum: Nat) -> S.Value:
  U.invoke(fuel,env,ys,i,ca,prior,a,b,S.table(c),j,S.word(minimum))

def work(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: S.Value,+minimum: Nat) -> S.Value:
  +key = S.calculate(S.Minus{},False{},S.Exact{},j,S.word(1n))
  +old = S.calculate(S.Minus{},False{},S.Exact{},j,S.word(2n))
  +check = S.binary(S.SignedGt{},S.Exact{},j,S.word(1n))
  +next = U.pending(fuel,env,ys,i,ca,prior,a,b,c,j,minimum)
  S.bind(L.read(ys,key),+cb => S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),cb),S.word(0n),S.word(1n)),
      +cost => T.initial(key,b,c,j,cost,
             +v => T.compare(a,old,L.matches(L.test(1n+i),check,ca,prior,cb,L.read(ys,old)),v,next))))

def result(c: List<&2,List<&2,Nat>>,minimum: Nat) -> S.Value:
  S.Good{S.Pair{S.Table{c},S.Word{minimum}}}

def tests(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: S.Value,+minimum: Nat,
         test:S.Value) -> S.Value:
  S.choose(test,work(fuel,env,ys,i,ca,prior,a,b,c,j,minimum),result(c,minimum))

def opened(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: S.Value,+minimum: Nat) ->
  {run(1n+fuel,env,ys,i,ca,prior,a,b,c,j,minimum) ==
   tests(fuel,env,ys,i,ca,prior,a,b,c,j,minimum,S.binary(S.SignedLt{},S.Exact{},j,S.word(1n+S.count(ys)))) : S.Value}:
  {==}

def stop(+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+minimum: Nat,
         ok: {Nat.is_lt(S.count(ys),65n) == True{} : Bool}) ->
  {run(1n,env,ys,i,ca,prior,a,b,c,S.word(1n+S.count(ys)),minimum) == result(c,minimum) : S.Value}:
  +n = S.count(ys)
  +end : Nat = 1n+n
  +test = S.binary(S.SignedLt{},S.Exact{},S.word(end),S.word(end))
  %Equal.sym(S.Value,run(1n,env,ys,i,ca,prior,a,b,c,S.word(1n+n),minimum),
     tests(0n,env,ys,i,ca,prior,a,b,c,S.word(1n+n),minimum,test),opened(0n,env,ys,i,ca,prior,a,b,c,S.word(1n+n),minimum)) :
    {_ == result(c,minimum) : S.Value}
  %Equal.sym(S.Value,test,S.bit(False{}),I.exits(end,I.widen(n,65n,130n,ok,{==}))) :
    {tests(0n,env,ys,i,ca,prior,a,b,c,S.word(1n+n),minimum,_) == result(c,minimum) : S.Value}
  {==}

def seal(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,
         +j:S.Value,+minimum:Nat,+x:S.Value,+row:List<&2,List<&2,Nat>>,+key:S.Value,+best:Nat,
         written:{S.apply(~S.revise,S.table(c),S.apply(~S.pair,j,S.apply(~S.pair,S.word(0n),x))) == S.table(row) : S.Value},
         increment:{S.calculate(S.Plus{},False{},S.Exact{},j,S.word(1n)) == key : S.Value},
         selected:{P.take(S.word(minimum),x) == S.word(best) : S.Value}) ->
  {U.saved(U.pending(fuel,env,ys,i,ca,prior,a,b,c,j,minimum),x) ==
   run(fuel,env,ys,i,ca,prior,a,b,row,key,best) : S.Value}:
  +raw = S.apply(~S.revise,S.table(c),S.apply(~S.pair,j,S.apply(~S.pair,S.word(0n),x)))
  +inc = S.calculate(S.Plus{},False{},S.Exact{},j,S.word(1n))
  +low = P.take(S.word(minimum),x)
  +next = run(fuel,env,ys,i,ca,prior,a,b,row,key,best)
  %Equal.sym(S.Value,raw,S.table(row),written) :
    {U.turn(fuel,env,ys,i,ca,prior,a,b,_,inc,low) == next : S.Value}
  %Equal.sym(S.Value,inc,key,increment) :
    {U.turn(fuel,env,ys,i,ca,prior,a,b,S.table(row),_,low) == next : S.Value}
  %Equal.sym(S.Value,low,S.word(best),selected) :
    {U.turn(fuel,env,ys,i,ca,prior,a,b,S.table(row),key,_) == next : S.Value}
  {==}

def save(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+minimum: Nat,+x: Nat,
         wc: {S.rows(c) == 65n : Nat},+inside: {Nat.is_lt(1n+j,65n) == True{} : Bool},
         bounded: {Nat.is_lt(x,131n) == True{} : Bool},small: {Nat.is_lt(minimum,65n) == True{} : Bool}) ->
  {U.saved(U.pending(fuel,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum),S.word(x)) ==
   run(fuel,env,ys,i,ca,prior,a,b,C.put(c,1n+j,x),S.word(2n+j),P.min(minimum,x)) : S.Value}:
  seal(fuel,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum,S.word(x),C.put(c,1n+j,x),S.word(2n+j),P.min(minimum,x),
       C.replace(c,1n+j,x,P.allowed(c,1n+j,wc,inside)),I.first(1n+j,inside),
       P.pick(minimum,x,I.widen(minimum,65n,131n,small,{==}),bounded))

def dispatch(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
             +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,
             +k:Nat,+minimum:Nat,+value:S.Value,+next:U.Pending(),
             eq:{next == U.pending(fuel,env,ys,i,ca,prior,a,b,c,S.word(k),minimum) : U.Pending()},
             ok:{S.bind(L.read(ys,L.subtract(k,1n)),+cb => S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),cb),S.word(0n),S.word(1n)),
                  +cost => T.initial(L.subtract(k,1n),b,c,S.word(k),cost,
                     +v => T.compare(a,L.subtract(k,2n),L.matches(L.test(1n+i),L.test(k),ca,prior,cb,L.read(ys,L.subtract(k,2n))),v,next)))) ==
                 U.saved(next,value) : S.Value}) ->
  {work(fuel,env,ys,i,ca,prior,a,b,c,S.word(k),minimum) ==
   U.saved(U.pending(fuel,env,ys,i,ca,prior,a,b,c,S.word(k),minimum),value) : S.Value}:
  %eq : {S.bind(L.read(ys,L.subtract(k,1n)),+cb => S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),cb),S.word(0n),S.word(1n)),
                  +cost => T.initial(L.subtract(k,1n),b,c,S.word(k),cost,
                     +v => T.compare(a,L.subtract(k,2n),L.matches(L.test(1n+i),L.test(k),ca,prior,cb,L.read(ys,L.subtract(k,2n))),v,_)))) ==
                 U.saved(_,value) : S.Value}
  ok

def charge(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+minimum: Nat,+n: Nat,
         +fit: {Nat.is_lt(j,S.count(ys)) == True{} : Bool},rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},
         +cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
         wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},+wc: {S.rows(c) == 65n : Nat},
         va: {C.valid(n,a) == True{} : Bool},+vb: {C.valid(n,b) == True{} : Bool},vc: {C.valid(1n+n,c) == True{} : Bool}) ->
  {work(fuel,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum) ==
   U.saved(U.pending(fuel,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum),S.word(E.value(a,b,c,ys,i,j,ca,prior))) : S.Value}:
  +inside = I.widen(j,S.count(ys),64n,fit,cols)
  +next = U.pending(fuel,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum)
  %Equal.sym(Nat,E.value(a,b,c,ys,i,j,ca,prior),T.extra(a,j,P.diagonal(b,j,c,Nat.is_eq(ca,L.at(ys,j))),L.cross(i,j,ca,prior,L.at(ys,j),ys)),{==}) :
    {work(fuel,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum) == U.saved(next,S.word(_)) : S.Value}
  dispatch(fuel,env,ys,i,ca,prior,a,b,c,1n+j,minimum,S.word(T.extra(a,j,P.diagonal(b,j,c,Nat.is_eq(ca,L.at(ys,j))),L.cross(i,j,ca,prior,L.at(ys,j),ys))),next,{==},
    E.cell(n,a,b,c,ys,i,j,ca,prior,next,fit,rows,inside,small,wa,wb,wc,va,vb,vc))

def advance(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: S.Value,+minimum: Nat,
           ok:{S.binary(S.SignedLt{},S.Exact{},j,S.word(1n+S.count(ys))) == S.bit(True{}) : S.Value}) ->
  {run(1n+fuel,env,ys,i,ca,prior,a,b,c,j,minimum) == work(fuel,env,ys,i,ca,prior,a,b,c,j,minimum) : S.Value}:
  +test = S.binary(S.SignedLt{},S.Exact{},j,S.word(1n+S.count(ys)))
  %Equal.sym(S.Value,run(1n+fuel,env,ys,i,ca,prior,a,b,c,j,minimum),
     tests(fuel,env,ys,i,ca,prior,a,b,c,j,minimum,test),opened(fuel,env,ys,i,ca,prior,a,b,c,j,minimum)) :
    {_ == work(fuel,env,ys,i,ca,prior,a,b,c,j,minimum) : S.Value}
  %Equal.sym(S.Value,test,S.bit(True{}),ok) :
    {tests(fuel,env,ys,i,ca,prior,a,b,c,j,minimum,_) == work(fuel,env,ys,i,ca,prior,a,b,c,j,minimum) : S.Value}
  {==}

def step(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+minimum: Nat,+n: Nat,
         +fit: {Nat.is_lt(j,S.count(ys)) == True{} : Bool},rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},
         +cols: {Nat.is_lt(S.count(ys),65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
         wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},+wc: {S.rows(c) == 65n : Nat},
         va: {C.valid(n,a) == True{} : Bool},+vb: {C.valid(n,b) == True{} : Bool},vc: {C.valid(1n+n,c) == True{} : Bool},
         low: {Nat.is_lt(minimum,65n) == True{} : Bool}) ->
  {run(1n+fuel,env,ys,i,ca,prior,a,b,c,S.word(1n+j),minimum) ==
   run(fuel,env,ys,i,ca,prior,a,b,C.put(c,1n+j,E.value(a,b,c,ys,i,j,ca,prior)),S.word(2n+j),
       P.min(minimum,E.value(a,b,c,ys,i,j,ca,prior))) : S.Value}:
  +inside = I.widen(j,S.count(ys),64n,fit,cols)
  +key = S.word(1n+j)
  +x = E.value(a,b,c,ys,i,j,ca,prior)
  +input = run(1n+fuel,env,ys,i,ca,prior,a,b,c,key,minimum)
  +one = work(fuel,env,ys,i,ca,prior,a,b,c,key,minimum)
  +next = U.saved(U.pending(fuel,env,ys,i,ca,prior,a,b,c,key,minimum),S.word(x))
  +goal = run(fuel,env,ys,i,ca,prior,a,b,C.put(c,1n+j,x),S.word(2n+j),P.min(minimum,x))
  Equal.trans(S.Value,input,one,goal,
    advance(fuel,env,ys,i,ca,prior,a,b,c,key,minimum,
      I.continues(1n+j,1n+S.count(ys),fit,I.widen(S.count(ys),65n,130n,cols,{==}))),
    Equal.trans(S.Value,one,next,goal,
      charge(fuel,env,ys,i,ca,prior,a,b,c,j,minimum,n,fit,rows,cols,small,wa,wb,wc,va,vb,vc),
      save(fuel,env,ys,i,ca,prior,a,b,c,j,minimum,x,wc,inside,
           T.fits(n,x,E.bounded(n,a,b,c,ys,i,j,ca,prior,inside,wb,vb),small),low)))
