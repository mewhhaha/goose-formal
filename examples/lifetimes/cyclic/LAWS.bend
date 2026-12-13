import Base
import ./Signed.bend as Z
import ./Lookup.bend as D
import ./Query.bend as Q
import ./Bits.bend as B
import ./Model.bend as Model

# A nonpositive frame needs no row. A recursive call needs no node.
def valid(positive: Bool, frame: Bool, recursive: Bool, node: Bool) -> Bool:
  Bool.or(Bool.not(positive),Bool.and(frame,Bool.or(recursive,node)))

def answer(positive: Bool, recursive: Bool, flags: Nat) -> Bool:
  Bool.and(positive,Bool.or(recursive,B.test(4n,flags)))

law cyclic:
  for +nodes: List<&2,List<&2,Nat>>
  for +frames: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(nodes,frames,id) ==
    Q.needed(valid(Cmp.is_gt(Z.compare(id,0n)),D.inside(frames,id),
      Nat.is_ne(D.field(frames,id,27n),0n),D.inside(nodes,D.field(frames,id,0n))),
      answer(Cmp.is_gt(Z.compare(id,0n)),Nat.is_ne(D.field(frames,id,27n),0n),
        D.field(nodes,D.field(frames,id,0n),1n))) : Maybe<&2,Bool>}
