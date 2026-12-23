import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./RootNumber.bend as N
import ./RootTables.bend as T

# A nonnegative key selects a row of root_nodes. A negative key selects
# row -1-key of root_symbols. The other table is returned unchanged.
def stored(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat) -> S.Value:
  Bool.pick(S.Value,Z.high(63n,i),
    T.record(False{},T.written(T.minus(),ys,j,v),xs),T.record(True{},T.written(T.minus(),xs,i,v),ys))

# What the reader finds under the same key after that store.
def reread(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat) -> S.Atom:
  Bool.pick(S.Atom,Z.high(63n,i),
    T.lookup(T.written(T.minus(),ys,j,v),j),T.lookup(T.written(T.minus(),xs,i,v),i))

def Allowed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(xs,ys,value,root),S.Exact{}) == S.bit(True{}) : S.Value}

# The second part is the read-back. check_root_head decodes the same key
# and returns the stored root. RootTables proves the remaining facts about
# T.written: prefix keeps every older row, filled places -1 in front of a
# key past the end, updated is the new slot and length the final size.
law root:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +value: Nat
  for +root: Nat
  for allowed: Allowed(xs,ys,value,root)
  {M.run(xs,ys,value,root) == stored(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))) : S.Value} &
  {reread(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))) == S.Word{B.low(64n,root)} : S.Atom}
