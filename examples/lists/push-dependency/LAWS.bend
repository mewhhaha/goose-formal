import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./PairSearch.bend as P
import ./Requires.bend as Req
import ./RowChoice.bend as Ch
import ./RowMatch.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z

# Negative identifiers are ignored, as is a pair already in the array.
def held(+xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare32(x,0n)),Bool.or(Cmp.is_lt(Z.compare32(y,0n)),
    Ch.flag(F.first(S.rows(xs),0n,S.rows(xs),xs,P.key(x,y)))))

def pushed(+xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,held(xs,x,y),xs,S.extend_cells(xs,[S.Scalar{x},S.Scalar{y}]))

law push_dependency:
  for +xs: List<&2,List<&2,Nat>>
  for +x: Nat
  for +y: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,x,y),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,x,y) == S.put(0n,S.table(pushed(xs,x,y)),S.blank()) : S.Value}
