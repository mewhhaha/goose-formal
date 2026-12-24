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

def run(+a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,top: Bool,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(body(),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)

def answer(p: W.Slot,i: Nat,st: W.State,out: Bool,inside: Bool,hit: Maybe<&2,D.Class>) -> K.Read:
  P.answer(p,i,st,out,inside,hit)

def execute(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {K.read(run(a,xs,ys,i,top,ls,m)) == P.observed(4n,a,xs,ys,i) : K.Read}:
  match top:
    case True{}: {==}
    case False{}: {==}

def simulate(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(run(a,xs,ys,i,top,ls,m)) ==
    answer(R.owner(a,xs),i,R.state(ys),X.outside(i,ys),
      Nat.is_lt(i,S.rows(ys)),G.lookup(ys,i)) : K.Read}:
  P.simulate(4n,a,xs,ys,i,run(a,xs,ys,i,top,ls,m),length,execute(top,a,xs,ys,i,ls,m))
