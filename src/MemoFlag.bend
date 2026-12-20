import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageTypeRule.bend as X
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./MemoInsert.bend as Insert

# A boolean classifier keeps its owner, index and result live across
# the inlined setter. A failed classifier never attempts a store.
def goal(p: W.Slot,i: Nat,r: X.Reply) -> L.View:
  match r:
    case X.Failed{}: L.SizeStop{}
    case X.Flagged{b,ys}: L.LiveSize{p,W.Long{i},W.Flag{b},R.state(ys)}

def length(a: R.ABI,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{_,ys}: {S.rows(ys) == S.rows(R.initial(a)) : Nat}

def changed(n: Nat,ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  Insert.replace(M.clean(ys,i,B.low(32n,i)),i,n,X.code(b))

def commit(n: Nat,+i: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{+b,+ys}:
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,changed(n,ys,i,b)},X.Failed{})
