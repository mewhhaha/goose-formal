import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req

import ./RowPlace.bend as P

def record(t: S.Value, +frame: Nat, +scope: Nat, +off: Bool, n: S.Value) -> S.Value:
  S.put(14n,t,S.put(140n,S.word(frame),S.put(141n,S.word(scope),S.put(143n,S.bit(off),S.put(144n,n,S.blank())))))

def cells(+frame: Nat, +scope: Nat, +node: Nat, +loop: Nat, +last: Nat, +seq: Nat, +step: Nat) -> List<&2,S.Cell>:
  [S.Scalar{S.bits64(node)},S.Scalar{frame},S.Scalar{scope},S.Scalar{S.bits64(loop)},S.Scalar{S.bits64(last)},S.Scalar{S.bits64(seq)},S.Scalar{step}]

def negative(+x: Nat) -> Bool:
  Cmp.is_lt(Z.compare(x,0n))

# During discovery, or without a node, nothing changes.
law skipped:
  for +xs: List<&2,List<&2,Nat>>
  for +frame: Nat
  for +scope: Nat
  for +off: Bool
  for +n: Nat
  for +node: Nat
  for +loop: Nat
  for +last: Nat
  for +seq: Nat
  for +step: Nat
  for skip: {Bool.or(off,negative(S.bits64(node))) == True{} : Bool}
  {M.run(xs,frame,scope,off,n,node,loop,last,seq,step) == record(S.table(xs),frame,scope,off,S.word(n)) : S.Value}

# Otherwise row n holds the new entry, whether it was spare or is new.
# Every other row stays, and the count goes up by one.
law push:
  for +xs: List<&2,List<&2,Nat>>
  for +frame: Nat
  for +scope: Nat
  for +off: Bool
  for +n: Nat
  for +node: Nat
  for +loop: Nat
  for +last: Nat
  for +seq: Nat
  for +step: Nat
  for keep: {Bool.or(off,negative(S.bits64(node))) == False{} : Bool}
  for ok: {G.eval(Req.entry(),C.inputs(xs,frame,scope,off,n,node,loop,last,seq,step),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,frame,scope,off,n,node,loop,last,seq,step) == record(S.table(P.placed(xs,n,cells(frame,scope,node,loop,last,seq,step))),frame,scope,off,S.word(S.sum(64n,n,1n))) : S.Value}
