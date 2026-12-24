import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Signed.bend as Z

# The token of the node, or -1 when the node is outside the table.
def token(+nodes: List<&2,List<&2,Nat>>, +node: Nat) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(node),S.word(0n)),
      S.binary(S.SignedLt{},S.Exact{},S.word(node),S.word(S.rows(nodes)))),
    S.widen32(S.word(S.cell(S.row_at(nodes,node),3n))),
    S.boundary(True{},0n))

# "data-region count is out of range"
def message() -> List<&2,Nat>:
  [100n,97n,116n,97n,45n,114n,101n,103n,105n,111n,110n,32n,99n,111n,117n,110n,116n,32n,105n,115n,32n,
   111n,117n,116n,32n,111n,102n,32n,114n,97n,110n,103n,101n]

# A negative operand or a sum of 2^63 or more is refused.
def refused(+x: Nat, +y: Nat) -> Bool:
  Bool.or(Z.high(63n,x),Bool.or(Z.high(63n,y),Z.high(63n,Nat.add(x,y))))

def summed(+nodes: List<&2,List<&2,Nat>>, +node: Nat, +x: Nat, +y: Nat) -> S.Value:
  S.choose(S.bit(refused(x,y)),
    S.apply(~S.pair,S.apply(~S.pair,S.apply(~S.pair,token(nodes,node),S.view(message())),S.bit(True{})),S.word(0n)),
    S.apply(~S.pair,S.bit(True{}),S.word(Nat.add(x,y))))

law sum:
  for +p0: List<&2, List<&2, Nat>>
  for +p1: Nat
  for +p2: Nat
  for +p3: Nat
  {Model.run(p0, p1, p2, p3) == summed(p0,S.bits64(p1),S.bits64(p2),S.bits64(p3)) : S.Value}
