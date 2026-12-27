import Base
import ./Semantics.bend as S
import ./DistanceCells.bend as C
import ./DistanceSweep.bend as D
import ./DistanceCandidate.bend as P
import ./DistanceCell.bend as E
import ./DistanceTrace.bend as T
import ./DistanceGuard.bend as G

# Read the resulting row again, including column zero and the last
# character. Ignore the unwritten suffix of the 65-word scratch row.
def least(n:Nat,+c:List<&2,List<&2,Nat>>) -> Nat:
  match n:
    case 0n: C.get(c,0n)
    case 1n++j: P.min(least(j,c),C.get(c,1n+j))

def reflexive(i:Nat) -> {Nat.is_eq(i,i) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+k: reflexive(k)

def apart(+i:Nat,+j:Nat,lt:{Nat.is_lt(j,i) == True{} : Bool}) ->
  {Nat.is_eq(i,j) == False{} : Bool}:
  match i j:
    case 0n 0n: C.fail({True{} == False{} : Bool},lt)
    case 0n 1n+k: {==}
    case 1n+i 0n: {==}
    case 1n+i 1n+j: apart(i,j,lt)

def earlier(+i:Nat,+j:Nat,lt:{Nat.is_lt(1n+j,i) == True{} : Bool}) ->
  {Nat.is_lt(j,i) == True{} : Bool}:
  match i j:
    case 0n +j: C.fail({Nat.is_lt(j,0n) == True{} : Bool},lt)
    case 1n+i 0n: {==}
    case 1n+i 1n+j: earlier(i,j,lt)

def current(+c:List<&2,List<&2,Nat>>,+i:Nat,+x:Nat,fit:{Nat.is_lt(i,S.rows(c)) == True{} : Bool}) ->
  {C.get(C.put(c,i,x),i) == x : Nat}:
  %Equal.sym(Nat,C.get(C.put(c,i,x),i),Bool.pick(Nat,Nat.is_eq(i,i),x,C.get(c,i)),
    D.readback(c,i,i,(+j => x),fit)) : {_ == x : Nat}
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},reflexive(i)) : {Bool.pick(Nat,_,x,C.get(c,i)) == x : Nat}
  {==}

def prior(+c:List<&2,List<&2,Nat>>,+i:Nat,+x:Nat,+j:Nat,fit:{Nat.is_lt(i,S.rows(c)) == True{} : Bool},
          lt:{Nat.is_lt(j,i) == True{} : Bool}) ->
  {C.get(C.put(c,i,x),j) == C.get(c,j) : Nat}:
  %Equal.sym(Nat,C.get(C.put(c,i,x),j),Bool.pick(Nat,Nat.is_eq(i,j),x,C.get(c,j)),
    D.readback(c,i,j,(+k => x),fit)) : {_ == C.get(c,j) : Nat}
  %Equal.sym(Bool,Nat.is_eq(i,j),False{},apart(i,j,lt)) :
    {Bool.pick(Nat,_,x,C.get(c,j)) == C.get(c,j) : Nat}
  {==}

def agree(+x:Nat,+y:Nat,+a:Nat,+b:Nat,left:{x == a : Nat},right:{y == b : Nat}) ->
  {P.min(x,y) == P.min(a,b) : Nat}:
  %left : {P.min(x,y) == P.min(_,b) : Nat}
  %right : {P.min(x,y) == P.min(x,_) : Nat}
  {==}

def kept(j:Nat,+c:List<&2,List<&2,Nat>>,+i:Nat,+x:Nat,+fit:{Nat.is_lt(i,S.rows(c)) == True{} : Bool},
         +lt:{Nat.is_lt(j,i) == True{} : Bool}) ->
  {least(j,C.put(c,i,x)) == least(j,c) : Nat}:
  match j:
    case 0n: prior(c,i,x,0n,fit,lt)
    case 1n++t:
      +next = C.put(c,i,x)
      agree(least(t,next),C.get(next,1n+t),least(t,c),C.get(c,1n+t),
        kept(t,c,i,x,fit,earlier(i,t,lt)),prior(c,i,x,1n+t,fit,lt))

def ahead(j:Nat) -> {Nat.is_lt(j,1n+j) == True{} : Bool}:
  match j:
    case 0n: {==}
    case 1n+k: ahead(k)

def updated(+j:Nat,+c:List<&2,List<&2,Nat>>,+x:Nat,+low:Nat,
            +fit:{Nat.is_lt(1n+j,S.rows(c)) == True{} : Bool},ok:{least(j,c) == low : Nat}) ->
  {least(1n+j,C.put(c,1n+j,x)) == P.min(low,x) : Nat}:
  +next = C.put(c,1n+j,x)
  agree(least(j,next),C.get(next,1n+j),low,x,
    Equal.trans(Nat,least(j,next),least(j,c),low,kept(j,c,1n+j,x,fit,ahead(j)),ok),
    current(c,1n+j,x,fit))

def inside(+j:Nat,+left:Nat,+n:Nat,
           bound:{Nat.is_lt(n,65n) == True{} : Bool},ends:{Nat.add(j,1n+left) == n : Nat}) ->
  {Nat.is_lt(1n+j,65n) == True{} : Bool}:
  D.bound(1n+j,left,1n+n,bound,%ends : {Nat.add(1n+j,1n+left) == 1n+_ : Nat} {==})

def Exact(+n:Nat,+v:T.Row()) -> Type:
  {least(n,T.values(v)) == T.best(v) : Nat}

def fold(left:Nat,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
         +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
         +j:Nat,+low:Nat,+n:Nat,+bound:{Nat.is_lt(n,65n) == True{} : Bool},
         +ends:{Nat.add(j,left) == n : Nat},+width:{S.rows(c) == 65n : Nat},ok:{least(j,c) == low : Nat}) ->
  Exact(n,T.fold(left,ys,i,ca,prior,a,b,c,j,low)):
  match left:
    case 0n:
      %D.finish(j,n,ends) : {least(_,c) == low : Nat}
      ok
    case 1n++k:
      +x = E.value(a,b,c,ys,i,j,ca,prior)
      +next = C.put(c,1n+j,x)
      +fit = P.allowed(c,1n+j,width,inside(j,k,n,bound,ends))
      fold(k,ys,i,ca,prior,a,b,next,1n+j,P.min(low,x),n,bound,D.continues(j,k,n,ends),
        Equal.trans(Nat,S.rows(next),S.rows(c),65n,C.width(c,1n+j,x),width),
        updated(j,c,x,low,fit,ok))

def measured(+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
             +a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
             bound:{Nat.is_lt(S.count(ys),65n) == True{} : Bool},+width:{S.rows(c) == 65n : Nat}) ->
  Exact(S.count(ys),T.measured(ys,i,ca,prior,a,b,C.put(c,0n,1n+i))):
  +n = S.count(ys)
  +first = C.put(c,0n,1n+i)
  fold(n,ys,i,ca,prior,a,b,first,0n,1n+i,n,bound,{==},
    Equal.trans(Nat,S.rows(first),S.rows(c),65n,C.width(c,0n,1n+i),width),
    current(c,0n,1n+i,P.allowed(c,0n,width,{==})))

def branch(+n:Nat,+v:T.Row(),+limit:Nat,+next:Nat,ok:Exact(n,v)) ->
  {G.choose(T.best(v),limit,next) == G.choose(least(n,T.values(v)),limit,next) : Nat}:
  %ok : {G.choose(_,limit,next) == G.choose(least(n,T.values(v)),limit,next) : Nat}
  {==}
