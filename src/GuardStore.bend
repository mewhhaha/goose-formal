import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./GuardScanCode.bend as C
import ./MemoFlagStore.bend as P

def body() -> W.Code:
  A.take(1n,A.after(16n,C.main()),W.End{})

def execute(+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat) ->
  P.Writes(body(),4n,b,a,xs,ys,i,ls,m):
  match b:
    case True{}: {==}
    case False{}: {==}
