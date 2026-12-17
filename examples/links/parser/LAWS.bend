import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./ListLinks.bend as L

def state(xs: List<&2,List<&2,Nat>>, first: Nat, last: Nat) -> S.Atom:
  S.Pair{S.Table{xs},S.Pair{S.Word{first},S.Word{last}}}

# A missing node is a no-op. The first insertion initializes both
# endpoints. Otherwise only the old tail's next field and last change.
def result(+xs: List<&2,List<&2,Nat>>, +first: Nat, +last: Nat, +node: Nat, skip: Bool, empty: Bool) -> S.Atom:
  Bool.pick(S.Atom,skip,state(xs,first,last),
    Bool.pick(S.Atom,empty,state(xs,node,node),state(L.replace(xs,last,6n,B.low(32n,node)),first,node)))

law link:
  for +xs: List<&2,List<&2,Nat>>
  for +first: Nat
  for +last: Nat
  for +node: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,first,last,node),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,first,last,node) ==
   S.Good{result(xs,first,last,node,Cmp.is_lt(L.sign(node)),Cmp.is_lt(L.sign(first)))} : S.Value}
