import Base
import ./BitmapChange.bend as D
import ./Capture.bend as C
import ./Goose.bend as G
import ./LiveCell.bend as V
import ./Model.bend as Model
import ./PairWrites.bend as P
import ./Requires.bend as Entry
import ./Semantics.bend as S

# The word, the group and both masks all come from the cell.
def final(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat,
          +k: Nat, +live: Bool) -> S.Atom:
  +i = P.group(k)
  V.outcome(xs,ys,cs,clock,k,i,P.group(i),V.mask(k),V.mask(i),live)

law set_cell:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +cs: List<&2,List<&2,Nat>>
  for +clock: Nat
  for +cell: Nat
  for +live: Bool
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,cs,clock,cell,live),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,cs,clock,cell,live) == S.Good{final(xs,ys,cs,clock,S.bits64(cell),live)} : S.Value}

# Tables that the three scans accept before the call are accepted after it.
# after is any cursor that a later scan may start from.
law scannable:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +cs: List<&2,List<&2,Nat>>
  for +clock: Nat
  for +cell: Nat
  for +live: Bool
  for +after: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,cs,clock,cell,live),S.Exact{}) == S.bit(True{}) : S.Value}
  for valid: {S.bitmap(S.table(xs),S.table(ys),S.word(after)) == S.bit(True{}) : S.Value}
  {D.scanned(Model.run(xs,ys,cs,clock,cell,live),after) == S.bit(True{}) : S.Value}
