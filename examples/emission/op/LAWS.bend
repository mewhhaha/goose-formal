import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def between(+x: Nat, lo: Nat, hi: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(x,lo)),Cmp.is_le(Z.compare(x,hi)))

# The i64 comparison instructions follow their i32 counterparts by
# eleven opcodes. Integer arithmetic and bit operations move by eighteen.
def opcode(+x: Nat, wide: Bool) -> Nat:
  Bool.pick(Nat,wide,
    Bool.pick(Nat,between(x,69n,79n),S.sum(64n,x,11n),
      Bool.pick(Nat,between(x,103n,120n),S.sum(64n,x,18n),x)),x)

law emit:
  for +xs: List<&2,Nat>
  for +i: Nat
  for +wide: Bool
  {Model.run(xs,i,wide) == S.Good{S.Buffer{xs,[B.low(8n,opcode(S.bits64(i),wide))]}} : S.Value}
