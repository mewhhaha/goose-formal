import Base
import ./Lookup.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TypeRow.bend as R

# Wasm value types in the binary format. 64 is the empty block type.
# 0 is the compiler's sentinel for an unresolved type.
def code(tag: Nat, count: Nat, wide: Bool) -> Nat:
  match tag:
    case 0n:
      0n
    case 1n:
      64n
    case 2n:
      127n
    case 3n:
      Bool.pick(Nat,Nat.is_eq(count,64n),126n,127n)
    case 4n:
      Bool.pick(Nat,Nat.is_eq(count,32n),125n,124n)
    case 5n:
      Bool.pick(Nat,wide,126n,127n)
    case 6n:
      Bool.pick(Nat,wide,123n,126n)
    case 7n:
      Bool.pick(Nat,wide,126n,127n)
    case 8n:
      Bool.pick(Nat,wide,126n,127n)
    case 9n:
      Bool.pick(Nat,wide,126n,127n)
    case 10n:
      126n
    case 11n:
      0n
    case 12n:
      0n
    case 13n:
      0n
    case 14n+other:
      127n

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat, wide: Bool) -> Nat:
  Bool.pick(Nat,R.available(xs,id),code(D.field(xs,id,0n),D.field(xs,id,2n),wide),0n)

law wasm_type:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +wide: Bool
  {Model.run(xs,id,wide) == S.word(answer(xs,id,wide)) : S.Value}
