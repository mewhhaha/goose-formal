import Base
import ./Capture.bend as A
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RelativeCode.bend as C
import ./RelativeExecution.bend as E
import ./RelativeLoop.bend as U
import ./RelativeProbe.bend as K
import ./RelativeRule.bend as Q
import ./RelativeSource.bend as O
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./Target.bend as T
import ./Wasm.bend as W

def outcome(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(U.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == U.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),U.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

# Expose the root body before entering the interpreter. The budgets stay
# abstract until the schedule matches the complete recursive program.
def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+own: Bool,
           +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat,+n: Nat) ->
  {W.revision_result(W.exec(W.descend_as(depth,1n+n,T.recursion(),3n,T.code()),R.start(T.inputs(xs,ys,i,own,r,d,h,e,g),ys),m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    X.value(xs,Q.run(S.schedule(depth,1n+n),own,S.Modulo{m},False{},xs,ys,D.At{i})) : S.Value}:
  +s = S.schedule(depth,1n+n)
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  +entry = R.start(T.inputs(xs,ys,i,own,r,d,h,e,g),ys)
  +v = Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{i})
  %C.schedule(depth,n) :
    {W.revision_result(W.exec(_,entry,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     X.value(xs,v) : S.Value}
  publish(W.exec(C.code(s),entry,m),v,xs,ys,
    E.induction(s,True{},a,own,xs,m,E.scheduled(depth,n))(True{},ys,i,W.BaseLocals{},{==}))

# Keep the raw entry expression in the theorem. Converting two differently
# packaged calls otherwise makes the kernel unfold the optimized function.
def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+own: Bool,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.mode_query(T.code(),T.inputs(xs,ys,i,own,r,d,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i,own),S.Modulo{m}) : S.Value}:
  +out = Q.result(own,S.Modulo{m},xs,ys,i)
  +target = G.eval(A.tree(),A.inputs(xs,ys,i,own),S.Modulo{m})
  Equal.trans(S.Value,W.mode_query(T.code(),T.inputs(xs,ys,i,own,r,d,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    out,target,linked(xs,ys,i,own,r,d,h,e,g,m,1n+S.rows(ys),S.rows(xs)),
    Equal.sym(S.Value,target,out,O.source(own,S.Modulo{m},xs,ys,i)))
