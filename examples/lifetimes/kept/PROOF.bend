import Base
import ./LAWS.bend as L
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def test(low: Bool, below: Bool, +inside: Bool, value: S.Value) -> S.Value:
  S.choose(S.bit(low),S.bit(True{}),S.choose(S.bit(below),
    S.binary(S.Ne{},S.Exact{},S.within(inside,value),S.word(0n)),S.bit(False{})))

# The unsigned test before a load finds a byte of the array.
def fetched(xs: List<&2,Nat>, i: Nat) ->
  {S.within(Nat.is_lt(i,S.count(xs)),S.fetch(xs,i)) ==
   S.within(Nat.is_lt(i,S.count(xs)),S.word(L.byte(xs,i))) : S.Value}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+j: {==}
    case x <> rest 0n: {==}
    case x <> rest 1n+j: fetched(rest,j)

def bounded(+low: Bool, +inside: Bool, +b: Nat) ->
  {S.predicate(test(low,inside,inside,S.word(b))) ==
   Some{Bool.or(low,Bool.and(inside,Nat.is_ne(b,0n)))} : Maybe<&2,Bool>}:
  match low inside:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def absent(+low: Bool, +inside: Bool, +b: Nat) ->
  {S.predicate(test(low,False{},inside,S.word(b))) == Some{Bool.or(low,False{})} : Maybe<&2,Bool>}:
  match low:
    case True{}: {==}
    case False{}: {==}

# A length with its sign bit set admits no positive index, and a negative
# index never reaches the length test.
def checked(+neg: Bool, +high: Bool, +i: Nat, +n: Nat, +b: Nat) ->
  {S.predicate(test(Cmp.is_le(Z.order(neg,False{},i,0n)),Cmp.is_lt(Z.order(neg,high,i,n)),Nat.is_lt(i,n),S.word(b))) ==
   Some{Bool.or(Cmp.is_le(Z.order(neg,False{},i,0n)),
     Bool.and(Cmp.is_lt(Z.order(neg,high,i,n)),Nat.is_ne(b,0n)))} : Maybe<&2,Bool>}:
  match neg high:
    case True{} _: {==}
    case False{} True{}: absent(Cmp.is_le(Nat.cmp(i,0n)),Nat.is_lt(i,n),b)
    case False{} False{}: bounded(Cmp.is_le(Nat.cmp(i,0n)),Nat.is_lt(i,n),b)

def L.lookup(xs,i):
  +xs = xs
  +i = i
  +n = S.count(xs)
  +low = Cmp.is_le(Z.compare(i,0n))
  +below = Cmp.is_lt(Z.compare(i,n))
  %Equal.sym(S.Value,S.within(Nat.is_lt(i,n),S.fetch(xs,i)),S.within(Nat.is_lt(i,n),S.word(L.byte(xs,i))),fetched(xs,i)) :
    {S.predicate(S.choose(S.bit(low),S.bit(True{}),S.choose(S.bit(below),
      S.binary(S.Ne{},S.Exact{},_,S.word(0n)),S.bit(False{})))) == Some{L.kept(xs,i)} : Maybe<&2,Bool>}
  checked(Z.high(63n,i),Z.high(63n,n),i,n,L.byte(xs,i))

def Safety.total(xs,i):
  +xs = xs
  +i = i
  (L.kept(xs,i),L.lookup(xs,i))
