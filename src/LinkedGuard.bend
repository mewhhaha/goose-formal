import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Guard.bend as H
import ./Bounds.bend as D

# A comparison on an i32 field can guard a second access through the
# sign-extended value. Lengths and fields may be arbitrary naturals.
def mixed(+negative: Bool, +large: Bool, +index: Nat, +wide: Nat, +size: Nat) ->
  H.Covered(Nat.is_lt(wide,size), Z.order(negative,False{},index,0n),
            Z.order(negative,large,wide,size)):
  match negative large:
    case True{} _:
      H.lower(Nat.is_lt(wide,size),Z.order(True{},large,wide,size))
    case False{} True{}:
      H.upper(Nat.is_lt(wide,size),Nat.cmp(index,0n))
    case False{} False{}:
      H.ordered(Nat.cmp(index,0n),Nat.cmp(wide,size))

def covered(+index: Nat, +size: Nat) ->
  H.Covered(Nat.is_lt(B.extend(31n,32n,index),size), Z.compare32(index,0n),
            Z.compare(B.extend(31n,32n,index),size)):
  +wide = B.extend(31n,32n,index)
  %Equal.sym(Bool,Z.high(63n,wide),Z.high(31n,index),D.extension_sign(31n,32n,index)) :
    H.Covered(Nat.is_lt(wide,size),Z.compare32(index,0n),Z.order(_,Z.high(63n,size),wide,size))
  mixed(Z.high(31n,index),Z.high(63n,size),index,wide,size)
