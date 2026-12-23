import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./NumberList.bend as N

def Allowed(+nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +out: List<&2,List<&2,Nat>>, +id: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(nodes,types,out,id),S.Exact{}) == S.bit(True{}) : S.Value}

# The words of a type. Void has none, a tuple has the type_id (column 10)
# of each node on its element list and every other type has its own id.
# The list starts at first (column 4 of the type), goes on at next (column
# 6 of the node) and ends at a negative index.
def words(+nodes: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +id: Nat) -> List<&2,List<&2,Nat>>:
  +row = S.row_at(types,id)
  +kind = S.cell(row,0n)
  known = Bool.not(Bool.or(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types)))))
  Bool.pick(List<&2,List<&2,Nat>>,known,
    Bool.pick(List<&2,List<&2,Nat>>,Nat.is_eq(kind,1n),Nil{},
      Bool.pick(List<&2,List<&2,Nat>>,Nat.is_eq(kind,13n),N.linked(1n+S.rows(nodes),nodes,10n,6n,S.cell(row,4n)),[[id]])),[[id]])

# The old elements stay in place and the words follow them in order.
law appended:
  for +nodes: List<&2,List<&2,Nat>>
  for +types: List<&2,List<&2,Nat>>
  for +out: List<&2,List<&2,Nat>>
  for +id: Nat
  for allowed: Allowed(nodes,types,out,id)
  {M.run(nodes,types,out,id) == S.put(0n,S.table(S.join_rows(out,words(nodes,types,id))),S.blank()) : S.Value}
