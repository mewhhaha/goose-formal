import Base
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StageMachine.bend as N
import ./StageRule.bend as Rule
import ./Wasm.bend as W

def observe(+r: Rule.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(N.end(r),5n,S.Good{D.record(xs,ys)}) == Rule.value(xs,r) : S.Value}:
  match r:
    case Rule.Failed{}: {==}
    case Rule.Staged{n,zs}: {==}

def publish(+f: W.Flow,+r: Rule.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == N.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == Rule.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),Rule.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),N.end(r),ok) : {R.observe(_,5n,input) == Rule.value(xs,r) : S.Value}
      observe(r,xs,ys)))

# Tie the linked code, the entry frame and the scratch allowance to the
# framed walk. The answer is a word and the rows are the revised ones.
def active(+code: W.Code,+body: W.Code,+ls: W.Locals,+frame: W.Locals,+m: Nat,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Rule.Reply,
           same: {code == body : W.Code},args: {ls == frame : W.Locals},
           budget: {W.allowance(body) == W.scratch() : Nat},
           ok: {R.finish(W.limited(body,R.start(frame,ys),m,1n+S.rows(xs))) == N.end(r) : W.Flow}) ->
  {W.walk_framed(code,ls,m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
    Rule.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(W.Locals,ls,frame,args) :
    {W.walk_framed(code,_,m,ys,5n,input,xs) == Rule.value(xs,r) : S.Value}
  %Equal.sym(W.Code,code,body,same) :
    {W.walk_framed(_,frame,m,ys,5n,input,xs) == Rule.value(xs,r) : S.Value}
  %Equal.sym(Nat,W.allowance(body),W.scratch(),budget) :
    {W.revision_result(W.limited_in(body,R.start(frame,ys),m,n,_),5n,input) == Rule.value(xs,r) : S.Value}
  publish(W.limited(body,R.start(frame,ys),m,n),r,xs,ys,ok)
