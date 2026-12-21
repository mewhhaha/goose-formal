import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./GuardScanCode.bend as C
import ./GuardRule.bend as G
import ./MemoFlagProbe.bend as P

# The first eleven instructions implement both the signed input
# guard and the inlined two-bit memo read. A cache miss keeps p and id.
def body() -> W.Code:
  A.take(11n,C.main(),W.End{})

def run(+a: R.ABI,xs: List<&2,List<&2,Nat>>,i: Nat,top: Bool,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(body(),R.start(K.params(top,R.owner(a,xs),i,ls),R.initial(a)),m)

def answer(p: W.Slot,i: Nat,st: W.State,out: Bool,inside: Bool,hit: Maybe<&2,D.Class>) -> K.Read:
  P.answer(p,i,st,out,inside,hit)

def execute(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(run(a,xs,i,top,ls,m)) == P.observed(4n,a,xs,i) : K.Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def simulate(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(run(a,xs,i,top,ls,m)) ==
    answer(R.owner(a,xs),i,R.state(R.initial(a)),X.outside(i,R.initial(a)),
      Nat.is_lt(i,S.rows(R.initial(a))),G.lookup(R.initial(a),i)) : K.Read}:
  P.simulate(4n,a,xs,i,run(a,xs,i,top,ls,m),execute(top,a,xs,i,ls,m))
