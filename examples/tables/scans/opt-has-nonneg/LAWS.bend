import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

import ./DownSweep.bend as DS

law matches:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +key: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,n,key) == Some{DS.result(xs,S.bits64(key),DS.previous(n))} : Maybe<&2,Bool>}

# The optimizer's active prefix consists of the first n cells.
# Spare entries after that prefix never contribute a match.
law active:
  for +xs: List<&2,List<&2,Nat>>
  for +n: Nat
  for +key: Nat
  for clear: {Z.high(63n,n) == False{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,n,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,n,key) == Some{DS.any(n,xs,S.bits64(key))} : Maybe<&2,Bool>}
