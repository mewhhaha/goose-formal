import Base
import ./Bits.bend as B
import ./CompactUnsigned.bend as U
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def compare(+xs: List<&2,Bool>, +x: Nat, low: {Bool.not(Z.high(31n,B.value(xs))) == True{} : Bool}) ->
  {S.binary(S.Eq{},S.Exact{},S.checked_signed(S.Exact{},31n,S.Good{S.Flags{xs}}),S.word(x)) ==
    S.bit(Nat.is_eq(x,B.value(xs))) : S.Value}:
  %Equal.sym(Bool,S.unsigned_fits(31n,S.Good{S.Flags{xs}}),True{},
    Equal.trans(Bool,S.unsigned_fits(31n,S.Good{S.Flags{xs}}),Bool.not(Z.high(31n,B.value(xs))),True{},
      U.fits(31n,xs),low)) :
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
