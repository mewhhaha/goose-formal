import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./PairWrites.bend as P
import ./Requires.bend as Entry
import ./Semantics.bend as S

def final(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, x: Nat, y: Nat) -> S.Atom:
  P.owner(P.edited(P.Mark{},xs,i,x),P.edited(P.Mark{},ys,P.group(i),y),S.EmptyRecord{})

# The word exists and the summary covers the word table, so neither loop
# runs. Both tables keep their length and only one word of each changes.
law reserve:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +word: Nat
  for +bit: Nat
  for +group_bit: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,word,bit,group_bit),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,word,bit,group_bit) == S.Good{final(xs,ys,S.bits64(word),S.bits64(bit),S.bits64(group_bit))} : S.Value}
