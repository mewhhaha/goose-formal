import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# Column 13 of the type table is the pool of a type, or -1.
def pool(+types: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  S.cell(S.row_at(types,S.bits64(id)),13n)

# "g_pool_origin_"
def prefix() -> List<&2,Nat>:
  [103n,95n,112n,111n,111n,108n,95n,111n,114n,105n,103n,105n,110n,95n]

# "g_pool_origin_<pool>()", or "0" for a negative pool.
def origin(+pool: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Z.high(63n,pool),[48n],S.concat(prefix(),S.concat(S.signed_digits(pool),[40n,41n])))

law emit:
  for +types: List<&2,List<&2,Nat>>
  for +xs: List<&2,Nat>
  for +id: Nat
  for inside: {Nat.is_lt(S.bits64(id),S.rows(types)) == True{} : Bool}
  for fits: {B.low(64n,pool(types,id)) == pool(types,id) : Nat}
  {Model.run(types,xs,id) == S.Good{S.Buffer{xs,origin(pool(types,id))}} : S.Value}
