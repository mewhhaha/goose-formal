import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as M
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def lookup(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  hit = Bool.and(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(xs))))
  Bool.pick(Nat,hit,S.cell(S.row_at(xs,i),0n),0n)

# Nonnegative roots are literal. A negative encoding selects -2 - enc,
# with -1 and out-of-range references both falling back to zero.
def decode(+enc: Nat, xs: List<&2,List<&2,Nat>>) -> Nat:
  +wide = B.extend(31n,32n,enc)
  i = S.bound_result(S.Minus{},64n,True{},1n,wide)
  Bool.pick(Nat,Cmp.is_ge(Z.compare32(enc,0n)),wide,lookup(xs,i))

law root:
  for +enc: Nat
  for +xs: List<&2,List<&2,Nat>>
  for ok: {G.eval(Requires.entry(),C.inputs(enc,xs),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(enc,xs) == S.word(decode(enc,xs)) : S.Value}
