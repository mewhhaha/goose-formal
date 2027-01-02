import Base
import ./Bits.bend as B
import ./CompactUnsigned.bend as U
import ./Semantics.bend as S
import ./Target.bend as Target

# The compiler folds the two casts to i32.const 4. Wasm puts the
# constant on the left, while matches tests the input against the bits.
def Target.execution(a,m):
  +a = a
  +xs = B.truncate(32n,B.expand([4n,0n,0n,0n,16n],64n))
  %Equal.sym(Bool,B.matches(xs,a),Nat.is_eq(a,4n),B.matches_value(xs,a)) : {S.bit(Nat.is_eq(4n,a)) == S.bit(_) : S.Value}
  %U.swap(4n,a) : {S.bit(Nat.is_eq(4n,a)) == S.bit(_) : S.Value}
  {==}
