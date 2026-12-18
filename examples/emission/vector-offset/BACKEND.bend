import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

def branch(+order: Cmp,+x: Nat,+y: Nat) ->
  {S.choose(S.bit(Cmp.is_le(order)),S.word(x),S.word(y)) ==
   S.choose(S.bit(Cmp.is_gt(order)),S.word(y),S.word(x)) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(chunk,size,m):
  +x = S.multiply(64n,S.bits64(chunk),16n)
  +s = S.bits64(size)
  branch(Z.compare(S.sum(64n,x,16n),s),x,S.difference(64n,s,16n))
