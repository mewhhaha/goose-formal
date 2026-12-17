import Base
import ./Bits.bend as B
import ./MemoMachine.bend as H
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,id,k,b,record,data,header,m):
  match b:
    case True{}:
      +xs = xs
      +id = id
      H.compute(xs,id,B.low(32n,id),k,2n,Nat.cmp(id,S.rows(xs)),{==})
    case False{}:
      +xs = xs
      +id = id
      H.compute(xs,id,B.low(32n,id),k,1n,Nat.cmp(id,S.rows(xs)),{==})
