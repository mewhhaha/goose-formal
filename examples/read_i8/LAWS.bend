import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Model.bend as Model

# A signed byte has the bit pattern found at the requested offset.
# Missing data is a successful return of (0, false). A fault cannot satisfy it.
def read(xs: List<&2, Nat>, i: Nat) -> S.Atom:
  match xs i:
    case Nil{} _:
      S.Pair{S.Int{8n, 0n}, S.Bit{False{}}}
    case h <> t 0n:
      S.Pair{S.Int{8n, h}, S.Bit{True{}}}
    case h <> t 1n+j:
      read(t, j)

law read_byte:
  for xs: List<&2, Nat>
  for i: Nat
  {Model.run(xs, i) == S.Good{read(xs, i)} : S.Value}

# A set sign bit alone puts the offset beyond a valid slice length.
law negative_byte:
  for xs: List<&2, Nat>
  for weight: Nat
  for low: Nat
  for valid: Z.Below(S.count(xs), weight)
  {Model.run(xs, Nat.add(weight, low)) == S.Good{S.Pair{S.Int{8n, 0n}, S.Bit{False{}}}} : S.Value}
