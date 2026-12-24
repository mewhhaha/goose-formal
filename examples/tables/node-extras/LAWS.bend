import Base
import ./Bucket.bend as K
import ./Model.bend as M
import ./NodeExtraAllowed.bend as A
import ./NodeExtras.bend as X
import ./Semantics.bend as S

# The answer is the row of the node with this id. A row that exists is found
# by the entry of the id, and the record stays the same. Otherwise a row is
# added, and its number plus one becomes the entry. A negative id is entered
# in the hash table, which is rebuilt at half load. Any other id selects an
# element of the direct index, which is made long enough first.
law node_extra_index:
  for +nodes: List<&2,List<&2,Nat>>
  for +slots: List<&2,List<&2,Nat>>
  for +direct: List<&2,List<&2,Nat>>
  for +extras: List<&2,List<&2,Nat>>
  for +count: Nat
  for +id: Nat
  for allowed: {A.allowed(nodes,slots,direct,extras,count,S.bits64(id)) == S.bit(True{}) : S.Value}
  {M.run(nodes,slots,direct,extras,count,id) ==
    X.result(X.Hash{64n,K.first()},nodes,slots,direct,extras,count,S.bits64(id)) : S.Value}

# An entry that exists is used again and changes nothing.
law node_extra_reuse:
  for +nodes: List<&2,List<&2,Nat>>
  for +slots: List<&2,List<&2,Nat>>
  for +direct: List<&2,List<&2,Nat>>
  for +extras: List<&2,List<&2,Nat>>
  for +count: Nat
  for +id: Nat
  for allowed: {A.allowed(nodes,slots,direct,extras,count,S.bits64(id)) == S.bit(True{}) : S.Value}
  for +row: Nat
  for found: {X.entry(X.Hash{64n,K.first()},slots,direct,extras,S.bits64(id)) == 1n+row : Nat}
  {M.run(nodes,slots,direct,extras,count,id) ==
    S.apply(~S.pair,S.word(row),X.record(nodes,slots,direct,extras,count)) : S.Value}

# Afterwards the entry of the id is the answer plus one, and that row holds
# the id. So a later call finds the same row, also after a rebuild. The
# direct index is not searched, so its old entry must name the right row.
law node_extra_names:
  for +nodes: List<&2,List<&2,Nat>>
  for +slots: List<&2,List<&2,Nat>>
  for +direct: List<&2,List<&2,Nat>>
  for +extras: List<&2,List<&2,Nat>>
  for +count: Nat
  for +id: Nat
  for allowed: {A.allowed(nodes,slots,direct,extras,count,S.bits64(id)) == S.bit(True{}) : S.Value}
  for honest: {X.honest(direct,extras,S.bits64(id)) == True{} : Bool}
  for +after: S.Atom
  for ran: {M.run(nodes,slots,direct,extras,count,id) == S.Good{after} : S.Value}
  {X.names(X.Hash{64n,K.first()},after,S.bits64(id)) == True{} : Bool}
