import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./DistanceIndex.bend as I
import ./DistanceCells.bend as C

# A comparison can only decrease a candidate. The same operation updates
# the running row minimum after the chosen value has been written.
def min(+old: Nat,+x: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_lt(x,old),x,old)

def take(+old: S.Value,+x: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},x,old),x,old)

def choose(b: Bool,+old: Nat,+x: Nat) ->
  {S.choose(S.bit(b),S.word(x),S.word(old)) == S.word(Bool.pick(Nat,b,x,old)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def pick(+old: Nat,+x: Nat,small: {Nat.is_lt(old,131n) == True{} : Bool},fit: {Nat.is_lt(x,131n) == True{} : Bool}) ->
  {take(S.word(old),S.word(x)) == S.word(min(old,x)) : S.Value}:
  %Equal.sym(Cmp,Z.compare(x,old),Nat.cmp(x,old),I.order(x,old,fit,small)) :
    {S.choose(S.bit(Cmp.is_lt(_)),S.word(x),S.word(old)) == S.word(min(old,x)) : S.Value}
  choose(Nat.is_lt(x,old),old,x)

def bound(+old: Nat,+x: Nat,+n: Nat,b: Bool,ok: {Nat.is_lt(old,n) == True{} : Bool},
          same: {Nat.is_lt(x,old) == b : Bool}) ->
  {Nat.is_lt(Bool.pick(Nat,b,x,old),n) == True{} : Bool}:
  match b:
    case False{}: ok
    case True{}: I.less(x,old,n,same,ok)

def smaller(+old: Nat,+x: Nat,+n: Nat,ok: {Nat.is_lt(old,n) == True{} : Bool}) ->
  {Nat.is_lt(min(old,x),n) == True{} : Bool}:
  bound(old,x,n,Nat.is_lt(x,old),ok,{==})

def allowed(+xs: List<&2,List<&2,Nat>>,+j: Nat,width: {S.rows(xs) == 65n : Nat},
            inside: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(xs),65n,width) : {Nat.is_lt(j,_) == True{} : Bool}
  inside

def value(+n: Nat,+xs: List<&2,List<&2,Nat>>,+j: Nat,ok: {C.valid(n,xs) == True{} : Bool},
          width: {S.rows(xs) == 65n : Nat},inside: {Nat.is_lt(j,65n) == True{} : Bool}) ->
  {Nat.is_lt(C.get(xs,j),1n+n) == True{} : Bool}:
  C.weight(n,xs,j,ok,allowed(xs,j,width,inside))

def plus(x: S.Value,y: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},x,y)

def index(xs: List<&2,List<&2,Nat>>,key: S.Value) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,key,S.word(0n)))

def offer(xs: List<&2,List<&2,Nat>>,key: S.Value,price: S.Value) -> S.Value:
  plus(index(xs,key),price)

def zero(+x: Nat,ok: {Nat.is_lt(x,130n) == True{} : Bool}) ->
  {plus(S.word(x),S.word(0n)) == S.word(x) : S.Value}:
  %A.right_zero(x) : {plus(S.word(x),S.word(0n)) == S.word(_) : S.Value}
  I.add(x,0n,%Equal.sym(Nat,Nat.add(x,0n),x,A.right_zero(x)) : {Nat.is_lt(_,131n) == True{} : Bool}
    C.small(x,130n,ok))

def price(b: Bool) -> Nat: Bool.pick(Nat,b,0n,1n)

def increment(+x: Nat,b: Bool) -> Nat: Bool.pick(Nat,b,x,1n+x)

def adjusted(+x: Nat,same: Bool,ok: {Nat.is_lt(x,130n) == True{} : Bool}) ->
  {plus(S.word(x),S.word(price(same))) == S.word(increment(x,same)) : S.Value}:
  match same:
    case True{}: zero(x,ok)
    case False{}: I.next(x,ok)

def adjusted_bound(+x: Nat,same: Bool,ok: {Nat.is_lt(x,130n) == True{} : Bool}) ->
  {Nat.is_lt(increment(x,same),131n) == True{} : Bool}:
  match same:
    case True{}: C.small(x,130n,ok)
    case False{}: ok

def read(+n: Nat,+xs: List<&2,List<&2,Nat>>,+j: Nat,+same: Bool,+key: S.Value,
         ok: {C.valid(n,xs) == True{} : Bool},+width: {S.rows(xs) == 65n : Nat},
         +inside: {Nat.is_lt(j,65n) == True{} : Bool},small: {Nat.is_lt(n,130n) == True{} : Bool},
         at: {key == S.word(j) : S.Value}) ->
  {offer(xs,key,S.word(price(same))) == S.word(increment(C.get(xs,j),same)) : S.Value}:
  +want = S.word(increment(C.get(xs,j),same))
  +cost = S.word(price(same))
  %Equal.sym(S.Value,key,S.word(j),at) : {offer(xs,_,cost) == want : S.Value}
  %Equal.sym(S.Value,index(xs,S.word(j)),S.word(C.get(xs,j)),C.read(xs,j,allowed(xs,j,width,inside))) :
    {plus(_,cost) == want : S.Value}
  adjusted(C.get(xs,j),same,I.widen(C.get(xs,j),1n+n,130n,value(n,xs,j,ok,width,inside),small))

def replace(+n: Nat,+xs: List<&2,List<&2,Nat>>,+j: Nat,+same: Bool,+key: S.Value,+old: Nat,
            +ok: {C.valid(n,xs) == True{} : Bool},+width: {S.rows(xs) == 65n : Nat},
            +inside: {Nat.is_lt(j,65n) == True{} : Bool},+small: {Nat.is_lt(n,130n) == True{} : Bool},
            at: {key == S.word(j) : S.Value},fit: {Nat.is_lt(old,131n) == True{} : Bool}) ->
  {take(S.word(old),offer(xs,key,S.word(price(same)))) == S.word(min(old,increment(C.get(xs,j),same))) : S.Value}:
  +x = C.get(xs,j)
  +other = increment(x,same)
  %Equal.sym(S.Value,offer(xs,key,S.word(price(same))),S.word(other),
    read(n,xs,j,same,key,ok,width,inside,small,at)) :
    {take(S.word(old),_) == S.word(min(old,other)) : S.Value}
  pick(old,other,fit,adjusted_bound(x,same,I.widen(x,1n+n,130n,value(n,xs,j,ok,width,inside),small)))

# The row at i-1 has bound n, the row under construction bound n+1.
# Only the up candidate needs an independently known source bound.
def up(b: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  1n+C.get(b,j)

def left(b: List<&2,List<&2,Nat>>,+j: Nat,c: List<&2,List<&2,Nat>>) -> Nat:
  min(up(b,1n+j),1n+C.get(c,j))

def diagonal(+b: List<&2,List<&2,Nat>>,+j: Nat,c: List<&2,List<&2,Nat>>,same: Bool) -> Nat:
  min(left(b,j,c),increment(C.get(b,j),same))

def limited(+n: Nat,+b: List<&2,List<&2,Nat>>,+j: Nat,+c: List<&2,List<&2,Nat>>,+same: Bool,
            ok: {C.valid(n,b) == True{} : Bool},width: {S.rows(b) == 65n : Nat},inside: {Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {Nat.is_lt(diagonal(b,j,c,same),2n+n) == True{} : Bool}:
  smaller(left(b,j,c),increment(C.get(b,j),same),2n+n,
    smaller(up(b,1n+j),1n+C.get(c,j),2n+n,value(n,b,1n+j,ok,width,inside)))
