import Base
import ./Capture.bend as A
import ./Goose.bend as G
import ./LayoutSchedule.bend as P
import ./RegionCache.bend as E
import ./ImageTypeCode.bend as N
import ./RegionCode.bend as C
import ./RegionInduction.bend as I
import ./RegionLoop.bend as U
import ./RegionRoot.bend as Z
import ./RegionRule.bend as D
import ./Semantics.bend as S
import ./SizeClass.bend as H
import ./SizeReturn.bend as R
import ./Target.bend as T
import ./Wasm.bend as W

def outcome(+r: E.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(U.end(r),5n,S.Good{H.record(xs,ys)}) == E.value(xs,r) : S.Value}:
  match r:
    case E.Failed{}: {==}
    case E.Width{w,rows}: {==}

def publish(+f: W.Flow,+r: E.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == U.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{H.record(xs,ys)}) == E.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{H.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),E.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),U.end(r),ok) : {R.observe(_,5n,input) == E.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

# The entry links its image query below a single recursion.
def embedded(+d: Nat,+n: Nat) ->
  {W.embedded(T.code(),T.queries(),d,n) == C.original(C.image(d,n)) : W.Code}:
  %N.linked(d,n) : {W.embedded(T.code(),T.queries(),d,n) == C.original(_) : W.Code}
  {==}

# Outer recursion consumes a decreasing type budget. The embedded
# image, class and field queries retain the original two table bounds.
def root(+depth: Nat,+links: Nat,+d: Nat,+n: Nat) ->
  {C.code(S.schedule(depth,links),1n,C.image(d,n)) ==
   W.descend(depth,links,T.recursion(),W.embedded(T.code(),T.queries(),d,n)) : W.Code}:
  %Equal.sym(W.Code,W.embedded(T.code(),T.queries(),d,n),C.original(C.image(d,n)),embedded(d,n)) :
    {C.code(S.schedule(depth,links),1n,C.image(d,n)) == W.descend(depth,links,T.recursion(),_) : W.Code}
  C.descent(depth,links,C.image(d,n))

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat,+links: Nat,
           proof: U.Query(S.schedule(depth,links),R.Header{r,d,h,e,g,ys},xs,m)) ->
  {W.revision_result(W.exec(W.descend(depth,links,T.recursion(),
      W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs))),R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys),m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    E.value(xs,D.run(S.schedule(depth,links),S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n)) : S.Value}:
  +s = S.schedule(depth,links)
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  +entry = R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys)
  +v = D.run(s,S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n)
  %root(depth,links,1n+S.rows(ys),1n+S.rows(xs)) :
    {W.revision_result(W.exec(_,entry,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     E.value(xs,v) : S.Value}
  publish(W.exec(U.code(s,1n,a,xs),entry,m),v,xs,ys,
    proof(ys,S.bits64(i),True{},W.BaseLocals{},{==}))

# Connect the entry state and the result before instantiating the code.
# Keeping the machine body abstract avoids reducing the recursive program
# when checking the two independent derivations.
def coupled(+code: W.Code,+ls: W.Locals,+m: Nat,+target: W.Immediate,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+v: S.Value,+goal: S.Value,
            ok: {W.revision_result(W.exec(W.descend(1n+S.rows(ys),1n+S.rows(xs),target,code),R.start(ls,ys),m),
                 5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value},
            same: {goal == v : S.Value}) ->
  {W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == goal : S.Value}:
  Equal.trans(S.Value,W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    v,goal,ok,Equal.sym(S.Value,goal,v,same))

def agree(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+v: S.Value,
          source: {v == D.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}) ->
  {v == E.value(xs,D.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n)) : S.Value}:
  source

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),T.inputs(xs,ys,i,r,d,h,e,g),m,
      T.recursion(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  +out = E.value(xs,D.run(S.schedule(depth,links),S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n))
  +target = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  coupled(W.embedded(T.code(),T.queries(),depth,links),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),xs,ys,out,target,
    linked(xs,ys,i,r,d,h,e,g,m,depth,links,I.induction(S.schedule(depth,links),True{},a,xs,m,P.schedule(depth,links))),
    agree(xs,ys,i,m,target,Z.source(S.Modulo{m},xs,ys,i)))
