import Base
import ./Bits.bend as B
import ./Groups.bend as D
import ./LAWS.bend as L
import ./Mask.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

# Skipping k least significant bits gives the quotient by 2^k, even
# when the list is shorter than k or has trailing zeroes.
def quotient(+k: Nat,+xs: List<&2,Bool>) ->
  {B.value(B.skip(k,xs)) == B.high(k,B.value(xs)) : Nat}:
  match k xs:
    case 0n bs: {==}
    case 1n+n Nil{}: Equal.sym(Nat,B.high(n,0n),0n,D.dropped(n))
    case 1n+ +n False{} <> +bs:
      %Equal.sym(Nat,B.half(Z.twice(B.value(bs))),B.value(bs),B.halve(B.value(bs))) :
        {B.value(B.skip(n,bs)) == B.high(n,_) : Nat}
      quotient(n,bs)
    case 1n+ +n True{} <> +bs:
      %Equal.sym(Nat,B.half(1n+Z.twice(B.value(bs))),B.value(bs),M.next(B.value(bs))) :
        {B.value(B.skip(n,bs)) == B.high(n,_) : Nat}
      quotient(n,bs)

def swap(x: Nat,y: Nat) -> {Nat.is_eq(x,y) == Nat.is_eq(y,x) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: {==}
    case 1n+i 1n+j: swap(i,j)

# The checked cast makes the same decision on either representation.
def fits(+k: Nat,+xs: List<&2,Bool>) ->
  {S.unsigned_fits(k,S.Good{S.Flags{xs}}) == S.unsigned_fits(k,S.word(B.value(xs))) : Bool}:
  %Equal.sym(Bool,B.matches(B.skip(k,xs),0n),Nat.is_eq(0n,B.value(B.skip(k,xs))),
    B.matches_value(B.skip(k,xs),0n)) : {_ == Bool.not(Z.high(k,B.value(xs))) : Bool}
  %Equal.sym(Nat,B.value(B.skip(k,xs)),B.high(k,B.value(xs)),quotient(k,xs)) :
    {Nat.is_eq(0n,_) == Bool.not(Z.high(k,B.value(xs))) : Bool}
  %Equal.sym(Bool,Bool.not(Z.high(k,B.value(xs))),Nat.is_eq(B.high(k,B.value(xs)),0n),
    D.below(k,B.value(xs))) : {Nat.is_eq(0n,B.high(k,B.value(xs))) == _ : Bool}
  swap(0n,B.high(k,B.value(xs)))

def compare(+xs: List<&2,Bool>, +x: Nat, low: {Bool.not(Z.high(31n,B.value(xs))) == True{} : Bool}) ->
  {S.binary(S.Eq{},S.Exact{},S.checked_signed(S.Exact{},31n,S.Good{S.Flags{xs}}),S.word(x)) ==
    S.bit(Nat.is_eq(x,B.value(xs))) : S.Value}:
  %Equal.sym(Bool,S.unsigned_fits(31n,S.Good{S.Flags{xs}}),True{},
    Equal.trans(Bool,S.unsigned_fits(31n,S.Good{S.Flags{xs}}),Bool.not(Z.high(31n,B.value(xs))),True{},
      fits(31n,xs),low)) :
    {S.binary(S.Eq{},S.Exact{},S.within(_,S.Good{S.Flags{xs}}),S.word(x)) == S.bit(Nat.is_eq(x,B.value(xs))) : S.Value}
  %B.matches_value(xs,x) : {S.bit(B.matches(xs,x)) == S.bit(_) : S.Value}
  {==}

def L.value(a):
  +a = a
  +xs = B.truncate(32n,B.expand([4n,0n,0n,0n,16n],64n))
  %Equal.sym(S.Value,S.binary(S.Eq{},S.Exact{},S.checked_signed(S.Exact{},31n,S.Good{S.Flags{xs}}),S.word(a)),
    S.bit(Nat.is_eq(a,4n)),compare(xs,a,{==})) :
    {S.predicate(_) == Some{Nat.is_eq(a,4n)} : Maybe<&2,Bool>}
  {==}

def Safety.total(a):
  (Nat.is_eq(a,4n),L.value(a))
