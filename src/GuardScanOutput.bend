import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./GuardPublish.bend as Pub

def observe(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(Pub.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),Pub.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      observe(r,xs,ys)))

# Tie the actual locals, scratch allowance and both bounds to the
# ordinary framed walk over the nested-query linker's exact output.
def active(+code: W.Code,+body: W.Code,+ls: W.Locals,+frame: W.Locals,+m: Nat,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
           same: {code == body : W.Code},args: {ls == frame : W.Locals},
           budget: {W.allowance(body) == W.scratch() : Nat},
           ok: {R.finish(W.limited(body,R.start(frame,ys),m,1n+S.rows(xs))) == Pub.end(r) : W.Flow}) ->
  {W.walk_framed(code,ls,m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
    X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(W.Locals,ls,frame,args) :
    {W.walk_framed(code,_,m,ys,5n,input,xs) == X.value(xs,r) : S.Value}
  %Equal.sym(W.Code,code,body,same) :
    {W.walk_framed(_,frame,m,ys,5n,input,xs) == X.value(xs,r) : S.Value}
  %Equal.sym(Nat,W.allowance(body),W.scratch(),budget) :
    {W.revision_result(W.limited_in(body,R.start(frame,ys),m,n,_),5n,input) == X.value(xs,r) : S.Value}
  publish(W.limited(body,R.start(frame,ys),m,n),r,xs,ys,ok)
