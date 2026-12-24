import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

def Allowed(+nodes: List<&2,List<&2,Nat>>, +work: List<&2,List<&2,Nat>>, +id: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(nodes,work,id),S.Exact{}) == S.bit(True{}) : S.Value}

def extended(+x: Nat) -> Nat:
  B.extend(31n,32n,x)

# The kind of a node is an i32 at column 2.
def kind(+nodes: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  extended(S.cell(S.row_at(nodes,id),2n))

def same(+a: Nat, +b: Nat) -> Bool:
  Nat.is_eq(a,b)

# A node that can hold no return statement is skipped: a literal or a name
# (12 to 17), an empty node, continue, a pattern and a declaration.
def followed(+k: Nat) -> Bool:
  outside = Bool.or(Cmp.is_lt(Z.compare(k,12n)),Cmp.is_gt(Z.compare(k,17n)))
  Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(outside,
    Bool.not(same(k,47n))),Bool.not(same(k,35n))),Bool.not(same(k,52n))),Bool.not(same(k,3n))),
    Bool.not(same(k,5n))),Bool.not(same(k,7n))),Bool.not(same(k,9n))),Bool.not(same(k,1n)))

# Any other node goes to the end of the list. The list keeps the rest.
law push:
  for +nodes: List<&2,List<&2,Nat>>
  for +work: List<&2,List<&2,Nat>>
  for +id: Nat
  for allowed: Allowed(nodes,work,id)
  {M.run(nodes,work,id) == S.put(0n,S.table(Bool.pick(List<&2,List<&2,Nat>>,followed(kind(nodes,id)),
     S.extend_cells(work,[S.Scalar{id}]),work)),S.blank()) : S.Value}
