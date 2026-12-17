import Base
import ./Bounds.bend as A
import ./Bits.bend as B
import ./SizeClass.bend as D
import ./SizeBounds.bend as K
import ./Narrowing.bend as N
import ./Sequence.bend as Q
import ./Semantics.bend as S
import ./SizeTotal.bend as U
import ./Signed.bend as Z

def nonnegative(+i: Nat,+high: Bool,sign: {Cmp.is_lt(Z.order(high,False{},i,0n)) == False{} : Bool}) ->
  {high == False{} : Bool}:
  match high:
    case True{}:
      U.impossible({True{} == False{} : Bool},Equal.sym(Bool,True{},False{},sign))
    case False{}: {==}

# The exact cast can accept a negative sign-extended i32. That case
# returns before the first memo access. On the other path the cast
# forces the unsigned key to be below 2^31.
def recover(+i: Nat,+x: Nat,+round: {B.extend(31n,32n,x) == i : Nat},
            sign: {Z.high(63n,i) == False{} : Bool}) ->
  {K.small(i) == True{} : Bool}:
  +full = B.extend(31n,32n,x)
  +lo = Z.high(31n,x)
  +hi = Z.high(63n,full)
  +clear = Equal.trans(Bool,lo,hi,False{},
    Equal.sym(Bool,hi,lo,A.extension_sign(31n,32n,x)),
    Equal.trans(Bool,hi,Z.high(63n,i),False{},(%round : {hi == Z.high(63n,_) : Bool} {==}),sign))
  %round : {K.small(_) == True{} : Bool}
  %Equal.sym(Bool,lo,False{},clear) :
    {K.small(B.fill(_,32n,32n,x)) == True{} : Bool}
  %Equal.sym(Bool,lo,False{},clear) :
    {Bool.not(_) == True{} : Bool}
  {==}

def small(+i: Nat,sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
          fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {K.small(i) == True{} : Bool}:
  +x = B.low(32n,i)
  +full = B.extend(31n,32n,x)
  +same = Equal.trans(Bool,Nat.is_eq(full,i),D.valid_key(S.Exact{},i),True{},
    Equal.sym(Bool,D.valid_key(S.Exact{},i),Nat.is_eq(full,i),N.signed32(i)),fits)
  recover(i,x,Q.identical(full,i,(%Equal.sym(Bool,Nat.is_eq(full,i),True{},same) : A.Truth(_) Unit{})),
    nonnegative(i,Z.high(63n,i),sign))
