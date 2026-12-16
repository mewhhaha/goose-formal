import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./PROOF.bend as P
import ./Target.bend as Target

def paths(+lo: Cmp, +hi: Cmp, +inside: Bool, +x: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(lo)),S.word(0n),
    S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.choose(S.bit(inside),S.word(x),S.Fault{}))) ==
    P.pick(lo,hi,inside,x) : S.Value}:
  match lo hi inside:
    case LT{} _ _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def branch(+sign: Cmp, +wide: Nat, +lo: Cmp, +hi: Cmp, +inside: Bool, +x: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),
    S.choose(S.bit(Cmp.is_lt(lo)),S.word(0n),
      S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.choose(S.bit(inside),S.word(x),S.Fault{}))),
    S.word(wide)) == S.choose(S.bit(Cmp.is_ge(sign)),S.word(wide),P.pick(lo,hi,inside,x)) : S.Value}:
  match sign:
    case LT{}: paths(lo,hi,inside,x)
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(enc,xs,ptr,m):
  +enc = enc
  +xs = xs
  +wide = B.extend(31n,32n,enc)
  +i = S.bound_result(S.Minus{},64n,True{},1n,wide)
  +n = S.rows(xs)
  branch(Z.compare32(enc,0n),wide,Z.compare(i,0n),Z.compare(i,n),Nat.is_lt(i,n),S.cell(S.row_at(xs,i),0n))
