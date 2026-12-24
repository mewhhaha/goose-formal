import Base
import ./FrameEnum.bend as E
import ./FrameInduction.bend as I
import ./FrameLinked.bend as B
import ./FrameRule.bend as Q
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Target.bend as G
import ./Wasm.bend as W

# The linked search answers with the rule at any depth.
def linked(+depth: Nat,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,+same: E.Linked(a,xs,k),+length: K.Count(a,ys)) ->
  {R.finish(W.limited(B.linked(depth,S.rows(xs),k),R.start(PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}),ys),m,1n+S.rows(xs))) ==
   RL.end(Q.run(S.schedule(depth,1n+S.rows(xs)),K.mode(m),Q.Owner{},xs,ys,D.At{i},0n)) : W.Flow}:
  +s = S.schedule(depth,1n+S.rows(xs))
  %B.descent(depth,S.rows(xs),k) :
    {R.finish(W.limited(_,R.start(PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}),ys),m,1n+S.rows(xs))) == RL.end(Q.run(s,K.mode(m),Q.Owner{},xs,ys,D.At{i},0n)) : W.Flow}
  I.induction(s,I.Every{True{}},k,a,xs,m,same,I.schedule(depth,S.rows(xs)))(ys,i,W.BaseLocals{},{==},length)

def outcome(+r: C.Reply,+xs: U.Rows(),ys: U.Rows()) -> {R.observe(RL.end(r),5n,S.Good{D.record(xs,ys)}) == C.value(xs,r) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{w,rows}: {==}

def publish(+f: W.Flow,+r: C.Reply,+xs: U.Rows(),+ys: U.Rows(),ok: {R.finish(f) == RL.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == C.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),C.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),RL.end(r),ok) : {R.observe(_,5n,input) == C.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

# The key arrives as a word of 64 bits.
def entry(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat) ->
  {G.inputs(xs,ys,i,r,l,h,e,g) == PP.params(True{},R.owner(R.Header{r,l,h,e,g,ys},xs),S.bits64(i),W.BaseLocals{}) : W.Locals}:
  {==}
