import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LiveCell.bend as V
import ./Model.bend as Model
import ./PairWrites.bend as P
import ./Requires.bend as Entry
import ./Semantics.bend as S

# The model reads each argument as its 64-bit pattern.
def final(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat,
          k: Nat, i: Nat, x: Nat, y: Nat, +live: Bool) -> S.Atom:
  +word = S.bits64(i)
  V.outcome(xs,ys,cs,clock,S.bits64(k),word,P.group(word),S.bits64(x),S.bits64(y),live)

law set_live:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +cs: List<&2,List<&2,Nat>>
  for +clock: Nat
  for +k: Nat
  for +i: Nat
  for +x: Nat
  for +y: Nat
  for +live: Bool
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,cs,clock,k,i,x,y,live),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,cs,clock,k,i,x,y,live) == S.Good{final(xs,ys,cs,clock,k,i,x,y,live)} : S.Value}
