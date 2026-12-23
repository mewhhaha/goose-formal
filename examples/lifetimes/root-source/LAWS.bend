import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Req
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./SourceMap.bend as R

def Allowed(+xs: List<&2,List<&2,Nat>>, +wl: Nat, +src: Nat) -> Data:
  {G.eval(Req.entry(),C.inputs(xs,wl,src),S.Exact{}) == S.bit(True{}) : S.Value}

# Reading the worker root back finds the source root. RootTables proves
# the remaining facts about T.written: prefix keeps every older row,
# filled places -1 in front of a key past the end, updated is the new
# slot and length the final size.
law source:
  for +xs: List<&2,List<&2,Nat>>
  for +wl: Nat
  for +src: Nat
  for allowed: Allowed(xs,wl,src)
  {M.run(xs,wl,src) == R.record(T.written(T.minus(),xs,B.low(64n,wl),B.low(32n,B.low(64n,src)))) : S.Value} &
  {T.lookup(T.written(T.minus(),xs,B.low(64n,wl),B.low(32n,B.low(64n,src))),B.low(64n,wl)) == S.Word{B.low(64n,src)} : S.Atom}
