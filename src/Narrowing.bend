import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# The fast, nonnegative branch of the signed cast checks only the
# magnitude. Show that this is equivalent to checking the full round trip.
def restored(+k: Nat, +extra: Nat, +x: Nat, +sign: Bool,
             head: {Z.high(k,x) == sign : Bool}, range: O.Half(sign,Z.weight(k),x)) ->
  {Bool.or(Bool.not(sign),Nat.is_eq(B.extend(k,extra,B.low(1n+k,x)),x)) ==
   Nat.is_eq(B.extend(k,extra,B.low(1n+k,x)),x) : Bool}:
  match sign:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Nat,B.low(1n+k,x),x,B.recover(1n+k,x,P.extend(k,x,range))) :
        {True{} == Nat.is_eq(B.extend(k,extra,_),x) : Bool}
      %Equal.sym(Bool,Z.high(k,x),False{},head) :
        {True{} == Nat.is_eq(B.fill(_,1n+k,extra,x),x) : Bool}
      Equal.sym(Bool,Nat.is_eq(x,x),True{},Q.reflexive(x))

law signed32:
  for +x: Nat
  {S.fits32(S.word(x)) == Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x) : Bool}

def signed32(x):
  +x = x
  restored(31n,32n,x,Z.high(31n,x),{==},O.sign(31n,x))

# A checked shift uses the original count. The low bits are the
# Wasm encoding, which would otherwise mask invalid counts.
def limit(+inside: Bool, +k: Nat, +x: Nat, range: {Nat.is_lt(x,Z.weight(k)) == inside : Bool}) ->
  {S.apply(~S.narrow,S.word(k),S.within(inside,S.word(x))) == S.within(inside,S.word(x)) : S.Value}:
  match inside:
    case True{}:
      fit = R.below(x,Z.weight(k),
        %Equal.sym(Bool,Nat.is_lt(x,Z.weight(k)),True{},range) : A.Truth(_) Unit{})
      %B.recover(k,x,fit) : {S.word(B.low(k,x)) == S.word(_) : S.Value}
      {==}
    case False{}:
      {==}

law count:
  for +k: Nat
  for +x: Nat
  {S.apply(~S.narrow,S.word(k),S.checked_signed(S.Exact{},k,S.word(x))) ==
    S.within(Nat.is_lt(x,Z.weight(k)),S.word(x)) : S.Value}

def count(k,x):
  +k = k
  +x = x
  %Equal.sym(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),Z.within(k,x)) :
    {S.apply(~S.narrow,S.word(k),S.within(_,S.word(x))) == S.within(Nat.is_lt(x,Z.weight(k)),S.word(x)) : S.Value}
  limit(Nat.is_lt(x,Z.weight(k)),k,x,{==})
