import Base
import ./DistanceSave.bend as U
import ./Semantics.bend as S
import ./DistanceIndex.bend as I
import ./DistanceCells.bend as C
import ./DistanceLetter.bend as L
import ./DistanceCandidate.bend as D

# Each stage binds its chosen minimum before evaluating the next one.
# Keep the rest of the inner loop abstract so it is only expanded after
# every read and checked addition has succeeded.
def third(+key:S.Value,+b: List<&2,List<&2,Nat>>,+j: S.Value,+price: S.Value,+old: S.Value,
          next: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(D.take(old,D.offer(b,key,price)),next)

def second(+key:S.Value,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: S.Value,+price: S.Value,+old: S.Value,
           next: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(D.take(old,D.offer(c,key,S.word(1n))),+x => third(key,b,j,price,x,next))

def initial(+key:S.Value,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: S.Value,+price: S.Value,
          next: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(D.offer(b,j,S.word(1n)),+x => second(key,b,c,j,price,x,next))

def fits(+n: Nat,+x: Nat,fit: {Nat.is_lt(x,2n+n) == True{} : Bool},small: {Nat.is_lt(n,129n) == True{} : Bool}) ->
  {Nat.is_lt(x,131n) == True{} : Bool}:
  I.less(x,2n+n,131n,fit,small)

def evaluated(+key:S.Value,+n: Nat,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+same: Bool,+at:{key == S.word(j) : S.Value},
           next: @+v:S.Value -> S.Value,
           +inside: {Nat.is_lt(1n+j,65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
           +wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat},
           +vb: {C.valid(n,b) == True{} : Bool},vc: {C.valid(1n+n,c) == True{} : Bool}) ->
  {initial(key,b,c,S.word(1n+j),S.word(D.price(same)),next) == next(S.word(D.diagonal(b,j,c,same))) : S.Value}:
  +jok = L.back(j,65n,inside)
  +fit = D.value(n,b,1n+j,vb,wb,inside)
  +x = D.up(b,1n+j)
  +y = D.left(b,j,c)
  +z = D.diagonal(b,j,c,same)
  +cost = S.word(D.price(same))
  +last = next(S.word(z))
  %Equal.sym(S.Value,D.offer(b,S.word(1n+j),S.word(1n)),S.word(x),
    D.read(n,b,1n+j,False{},S.word(1n+j),vb,wb,inside,C.small(n,129n,small),{==})) :
    {S.bind(_,+value => second(key,b,c,S.word(1n+j),cost,value,next)) == last : S.Value}
  %Equal.sym(S.Value,D.take(S.word(x),D.offer(c,key,S.word(1n))),S.word(y),
    D.replace(1n+n,c,j,False{},key,x,vc,wc,jok,small,at,fits(n,x,fit,small))) :
    {S.bind(_,+value => third(key,b,S.word(1n+j),cost,value,next)) == last : S.Value}
  %Equal.sym(S.Value,D.take(S.word(y),D.offer(b,key,cost)),S.word(z),
    D.replace(n,b,j,same,key,y,vb,wb,jok,C.small(n,129n,small),at,
      fits(n,y,D.smaller(x,1n+C.get(c,j),2n+n,fit),small))) :
    {S.bind(_,next) == last : S.Value}
  {==}

def offers(+n: Nat,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: Nat,+same: Bool,
           next: @+v:S.Value -> S.Value,
           +inside: {Nat.is_lt(1n+j,65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
           +wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat},
           +vb: {C.valid(n,b) == True{} : Bool},vc: {C.valid(1n+n,c) == True{} : Bool}) ->
  {initial(L.subtract(1n+j,1n),b,c,S.word(1n+j),S.word(D.price(same)),next) == next(S.word(D.diagonal(b,j,c,same))) : S.Value}:
  evaluated(L.subtract(1n+j,1n),n,b,c,j,same,L.subtracts(1n+j,1n,j,I.prior(j,inside)),next,inside,small,wb,wc,vb,vc)

def zero(i: Nat,a: Nat,b: Nat,c: Nat,ys: List<&2,Nat>) ->
  {L.cross(i,0n,a,b,c,ys) == False{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+n: {==}

def extra(+a: List<&2,List<&2,Nat>>,j: Nat,+old: Nat,swap: Bool) -> Nat:
  match j:
    case 0n: old
    case 1n+t: Bool.pick(Nat,swap,D.min(old,D.up(a,t)),old)

def bounded(+a: List<&2,List<&2,Nat>>,j: Nat,+old: Nat,+n: Nat,swap: Bool,
            ok: {Nat.is_lt(old,n) == True{} : Bool}) ->
  {Nat.is_lt(extra(a,j,old,swap),n) == True{} : Bool}:
  match j swap:
    case 0n _: ok
    case 1n+t False{}: ok
    case 1n+t True{}: D.smaller(old,D.up(a,t),n,ok)

def selected(test: Bool,+x: Nat,+old: Nat,+next: U.Pending()) ->
  {S.choose(S.bit(test),S.bind(S.word(x),+v => U.saved(next,v)),U.saved(next,S.word(old))) ==
   U.saved(next,S.word(Bool.pick(Nat,test,x,old))) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def compare(a: List<&2,List<&2,Nat>>,key: S.Value,gate: S.Value,+old: S.Value,+next: U.Pending()) -> S.Value:
  S.choose(gate,S.bind(D.take(old,D.offer(a,key,S.word(1n))),+v => U.saved(next,v)),U.saved(next,old))

def Key(+j:Nat,+key:S.Value) -> Type:
  @+t:Nat -> @eq:{j == 1n+t : Nat} -> {key == S.word(t) : S.Value}

def witness(+j:Nat,+t:Nat,eq:{j == 1n+t : Nat}) ->
  @inside:{Nat.is_lt(1n+j,65n) == True{} : Bool} -> {L.subtract(1n+j,2n) == S.word(t) : S.Value}:
  %Equal.sym(Nat,j,1n+t,eq) :
    (@inside:{Nat.is_lt(1n+_,65n) == True{} : Bool} -> {L.subtract(1n+_,2n) == S.word(t) : S.Value})
  inside => L.subtracts(2n+t,2n,t,I.earlier(t,inside))

def key_at(+j:Nat,inside:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  Key(j,L.subtract(1n+j,2n)):
  +t => eq => witness(j,t,eq,inside)

def tested(+key:S.Value,+n: Nat,+a: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+x: Nat,+y: Nat,+z: Nat,+ys: List<&2,Nat>,
           +old: Nat,+next: U.Pending(),inside: {Nat.is_lt(1n+j,65n) == True{} : Bool},
           small: {Nat.is_lt(n,129n) == True{} : Bool},wa: {S.rows(a) == 65n : Nat},
           va: {C.valid(n,a) == True{} : Bool},bound: {Nat.is_lt(old,131n) == True{} : Bool},known:Key(j,key)) ->
  {compare(a,key,S.bit(L.cross(i,j,x,y,z,ys)),S.word(old),next) ==
   U.saved(next,S.word(extra(a,j,old,L.cross(i,j,x,y,z,ys)))) : S.Value}:
  match j:
    case 0n:
      %Equal.sym(Bool,L.cross(i,0n,x,y,z,ys),False{},zero(i,x,y,z,ys)) :
        {compare(a,key,S.bit(_),S.word(old),next) == U.saved(next,S.word(old)) : S.Value}
      {==}
    case 1n++t:
      +test = L.cross(i,1n+t,x,y,z,ys)
      +value = D.min(old,D.up(a,t))
      +older = L.back(t,65n,L.back(1n+t,65n,inside))
      %Equal.sym(S.Value,D.take(S.word(old),D.offer(a,key,S.word(1n))),S.word(value),
        D.replace(n,a,t,False{},key,old,va,wa,older,C.small(n,129n,small),known(t,{==}),bound)) :
        {S.choose(S.bit(test),S.bind(_,+v => U.saved(next,v)),U.saved(next,S.word(old))) == U.saved(next,S.word(extra(a,1n+t,old,test))) : S.Value}
      selected(test,value,old,next)

def branch(+n: Nat,+a: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+x: Nat,+y: Nat,+z: Nat,+ys: List<&2,Nat>,
           +old: Nat,+next: U.Pending(), +inside: {Nat.is_lt(1n+j,65n) == True{} : Bool},
           small: {Nat.is_lt(n,129n) == True{} : Bool},wa: {S.rows(a) == 65n : Nat},
           va: {C.valid(n,a) == True{} : Bool},bound: {Nat.is_lt(old,131n) == True{} : Bool}) ->
  {compare(a,L.subtract(1n+j,2n),S.bit(L.cross(i,j,x,y,z,ys)),S.word(old),next) ==
   U.saved(next,S.word(extra(a,j,old,L.cross(i,j,x,y,z,ys)))) : S.Value}:
  tested(L.subtract(1n+j,2n),n,a,i,j,x,y,z,ys,old,next,inside,small,wa,va,bound,key_at(j,inside))
