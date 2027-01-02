import Base
import ./Bits.bend as B
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

# Truncating after a wider instruction keeps exactly the pointwise
# result on the low n bits of its inputs.
def prefix(+n: Nat,+k: Nat,+a: Nat,+b: Nat) ->
  {B.truncate(n,B.xor(B.digits(Nat.add(n,k),a),B.digits(Nat.add(n,k),b))) ==
   B.xor(B.digits(n,a),B.digits(n,b)) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++j:
      +bit = Bool.xor(B.odd(a),B.odd(b))
      +w = Nat.add(j,k)
      %prefix(j,k,B.half(a),B.half(b)) :
        {bit <> B.truncate(j,B.xor(B.digits(w,B.half(a)),B.digits(w,B.half(b)))) ==
         bit <> _ : List<&2,Bool>}
      {==}

def Target.execution(a,b,m):
  +a = a
  +b = b
  +wide = B.xor(B.digits(32n,a),B.digits(32n,b))
  %Equal.sym(Nat,B.exclusive(16n,a,b),B.value(B.xor(B.digits(16n,a),B.digits(16n,b))),
             P.decode(16n,a,b)) :
    {S.word(B.value(B.truncate(16n,wide))) == S.word(_) : S.Value}
  %prefix(16n,16n,a,b) :
    {S.word(B.value(B.truncate(16n,wide))) == S.word(B.value(_)) : S.Value}
  {==}
