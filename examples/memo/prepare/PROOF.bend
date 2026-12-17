import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MemoRows.bend as M
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def L.invalidate(xs,id,ok):
  +xs = xs
  +id = id
  M.exact(xs,id,Nat.is_lt(id,S.rows(xs)),Bool.not(Z.high(31n,id)),
    Nat.is_eq(B.extend(31n,32n,B.low(32n,id)),id),{==},{==},
    T.yes(G.eval(R.entry(),C.inputs(xs,id),S.Exact{}),ok))

def Safety.total(xs,id,ok):
  +xs = xs
  +id = id
  (M.owner(M.clean(xs,id,id)),L.invalidate(xs,id,ok))

def Safety.satisfiable():
  ([[]],(0n,{==}))
