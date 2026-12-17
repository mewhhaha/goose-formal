import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./ListLinks.bend as L

def item(value: Nat) -> List<&2,S.Cell>:
  [S.Scalar{value},S.Ones{64n}]

# The old length becomes the tail. Only an old row may be relinked.
# Describe the append last, so the new row always ends in -1.
def result(+xs: List<&2,List<&2,Nat>>, +first: Nat, last: Nat, count: Nat, value: Nat, +empty: Bool) -> S.Atom:
  +id = S.rows(xs)
  prefix = Bool.pick(List<&2,List<&2,Nat>>,empty,xs,L.replace(xs,last,1n,id))
  head = Bool.pick(Nat,empty,id,first)
  S.Pair{S.Table{S.extend_cells(prefix,item(value))},
    S.Pair{S.Word{head},S.Pair{S.Word{id},S.Word{S.sum(64n,count,1n)}}}}

law append:
  for +xs: List<&2,List<&2,Nat>>
  for +first: Nat
  for +last: Nat
  for +count: Nat
  for +value: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,first,last,count,value),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,first,last,count,value) == S.Good{result(xs,first,last,count,value,Cmp.is_lt(L.sign(last)))} : S.Value}
