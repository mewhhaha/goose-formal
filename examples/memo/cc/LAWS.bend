import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# A stale tag is a miss. Otherwise read the requested pair of flag bits.
def flags(+row: List<&2,Nat>, id: Nat, shift: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_ne(S.cell(row,24n),B.low(32n,id)),0n,
    B.masked(32n,B.high(B.low(5n,shift),S.cell(row,25n)),3n))

law read:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +shift: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,id,shift),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id,shift) == S.word(flags(S.row_at(xs,id),id,shift)) : S.Value}
