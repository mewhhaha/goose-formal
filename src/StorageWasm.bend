import Base
import ./Capture.bend as A
import ./ClonePlan.bend as J
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageInduction.bend as I
import ./StorageLoop.bend as U
import ./StorageRule.bend as Q
import ./StorageRoot.bend as Source
import ./Target.bend as T
import ./Wasm.bend as W

def outcome(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(U.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,rows}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == U.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),U.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat) ->
  {W.revision_result(W.exec(W.descend(depth,1n+S.rows(xs),T.recursion(),T.code()),
      R.start(T.inputs(xs,ys,i,r,l,h,e,g),ys),m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    X.value(xs,Q.run(S.schedule(depth,1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{i})) : S.Value}:
  +s = S.schedule(depth,1n+S.rows(xs))
  +a : R.ABI = R.Header{r,l,h,e,g,ys}
  +start = R.start(T.inputs(xs,ys,i,r,l,h,e,g),ys)
  +v = Q.run(s,S.Modulo{m},xs,ys,D.At{i})
  %C.descent(depth,S.rows(xs)) :
    {W.revision_result(W.exec(_,start,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     X.value(xs,v) : S.Value}
  publish(W.exec(C.code(s),start,m),v,xs,ys,
    I.induction(s,True{},True{},a,xs,m,J.schedule(depth,S.rows(xs)))(ys,i,W.BaseLocals{},{==}))

# Keep the two derivations separate when specializing the budget.
def coupled(+code: W.Code,+ls: W.Locals,+m: Nat,+target: W.Immediate,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+v: S.Value,+goal: S.Value,
            ok: {W.revision_result(W.exec(W.descend(1n+S.rows(ys),1n+S.rows(xs),target,code),
                  R.start(ls,ys),m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value},
            same: {goal == v : S.Value}) ->
  {W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == goal : S.Value}:
  Equal.trans(S.Value,W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    v,goal,ok,Equal.sym(S.Value,goal,v,same))

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  coupled(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),xs,ys,Q.result(S.Modulo{m},xs,ys,i),
    G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}),
    linked(xs,ys,i,r,l,h,e,g,m,1n+S.rows(ys)),Source.source(S.Modulo{m},xs,ys,i))
