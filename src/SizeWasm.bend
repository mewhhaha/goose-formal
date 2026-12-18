import Base
import ./SizeExecution.bend as X
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeCode.bend as C
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./LayoutSchedule.bend as P
import ./SizeSource.bend as Q
import ./Target.bend as T
import ./Goose.bend as G
import ./Capture.bend as A

# Expose the root body before entering the interpreter. Converting
# equivalent aliases under execution would normalize the entire body.
def root(+depth: Nat,+links: Nat) ->
  {C.code(S.schedule(depth,links)) == W.descend(depth,links,T.recursion(),T.code()) : W.Code}:
  C.schedule(depth,links)

# Delay specialization to the actual row counts until the rewritten
# schedule has been matched against the complete recursive program.
def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat,+links: Nat) ->
  {W.revision_result(W.exec(W.descend(depth,links,T.recursion(),T.code()),R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys),m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    D.value(xs,D.run(S.schedule(depth,links),S.Modulo{m},xs,ys,D.At{S.bits64(i)},D.Class0{})) : S.Value}:
  +s = S.schedule(depth,links)
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  +entry = R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys)
  +v = D.run(s,S.Modulo{m},xs,ys,D.At{S.bits64(i)},D.Class0{})
  %root(depth,links) :
    {W.revision_result(W.exec(_,entry,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     D.value(xs,v) : S.Value}
  R.publish(W.exec(C.code(s),entry,m),v,xs,ys,
    X.induction(s,True{},a,xs,m,P.schedule(depth,links))(ys,S.bits64(i),True{},W.BaseLocals{},{==}))

# Keep the raw entry expression in the theorem. Converting two differently
# packaged calls otherwise makes the kernel unfold the optimized function.
def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +out = D.result(S.Modulo{m},xs,ys,S.bits64(i))
  +target = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.recursive(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    out,target,linked(xs,ys,i,r,d,h,e,g,m,1n+S.rows(ys),1n+S.rows(xs)),
    Equal.sym(S.Value,target,out,Q.source(S.Modulo{m},xs,ys,i)))
