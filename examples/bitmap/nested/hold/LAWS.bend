import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LiveCell.bend as V
import ./Model.bend as Model
import ./PairWrites.bend as P
import ./Requires.bend as Entry
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SlotBits.bend as I

# at is the signed slot of the symbol. Only its bit can change, and only
# if the symbol is in the slot table and its slot is not negative.
def final(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +live: Bool) -> S.Atom:
  +at = I.slot(ys,i)
  +held = I.applies(Z.compare(i,0n),Z.compare(i,S.rows(ys)),Z.compare(at,0n))
  I.record(Bool.pick(List<&2,List<&2,Nat>>,held,P.edited(I.side(live),xs,P.group(at),V.mask(at)),xs),i,ys)

law hold:
  for +xs: List<&2,List<&2,Nat>>
  for +last: Nat
  for +ys: List<&2,List<&2,Nat>>
  for +symbol: Nat
  for +live: Bool
  for ok: {G.eval(Entry.entry(),C.inputs(xs,last,ys,symbol,live),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,last,ys,symbol,live) == S.Good{final(xs,ys,symbol,live)} : S.Value}
