import Base
import ./Bits.bend as B
import ./CompactUnsigned.bend as U
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.value(a):
  +a = a
  +xs = B.truncate(32n,B.expand([4n,0n,0n,0n,16n],64n))
  %Equal.sym(S.Value,S.decoded(S.checked_narrow(S.Word{16n},S.Flags{xs})),
    S.checked_narrow(S.Word{16n},S.Word{B.value(xs)}),U.half(xs)) :
    {S.predicate(S.binary(S.Eq{},S.Exact{},S.word(a),_)) == Some{Nat.is_eq(a,4n)} : Maybe<&2,Bool>}
  {==}

# 2^16 would wrap to zero if truncated before the check.
def overflow() ->
  {S.checked_narrow(S.Word{16n},S.Flags{B.truncate(32n,B.unit64(16n))}) == S.Fault{} : S.Value}:
  {==}

def Safety.total(a):
  (Nat.is_eq(a,4n),L.value(a))
