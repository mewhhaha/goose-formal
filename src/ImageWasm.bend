import Base
import ./SizeReturn.bend as Y
import ./ImageExecution.bend as X
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./Target.bend as T
import ./ImageFrame.bend as H
import ./ImageSource.bend as Q
import ./Goose.bend as G
import ./Capture.bend as K

def live(f: W.Flow) -> W.Locals:
  match f:
    case W.Fork{b,x,y}: Bool.pick(W.Locals,b,live(x),live(y))
    case W.Run{ls,s,st}: ls
    case _: W.BaseLocals{}

def restore(f: W.Flow,ls: W.Locals) -> W.Flow:
  match f:
    case W.Run{_,s,st}: W.Run{ls,s,st}
    case other: other

def observe(+f: W.Flow) -> {W.observe(f) == W.observe(restore(H.finish(f),live(f))) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: observe(yes)
    case W.Fork{False{},yes,no}: observe(no)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def result(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+r: Maybe<&2,Bool>) -> {W.observe(restore(H.end(ys,r),ls)) == D.value(r) : S.Value}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def publish(+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+r: Maybe<&2,Bool>,ok: {H.finish(f) == H.end(ys,r) : W.Flow}) ->
  {W.observe(f) == D.value(r) : S.Value}:
  %Equal.sym(S.Value,W.observe(f),W.observe(restore(H.finish(f),live(f))),observe(f)) : {_ == D.value(r) : S.Value}
  %Equal.sym(W.Flow,H.finish(f),H.end(ys,r),ok) : {W.observe(restore(_,live(f))) == D.value(r) : S.Value}
  result(ys,live(f),r)

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat,+links: Nat) ->
  {W.observe(W.exec(C.linked(depth,links),H.start(ys,T.inputs(xs,ys,i,r,d,h,e,g)),m)) ==
   D.value(D.run(S.schedule(depth,1n+links),xs,ys,R.At{i})) : S.Value}:
  +s = S.schedule(depth,1n+links)
  +a : Y.ABI = Y.Header{r,d,h,e,g,ys}
  +entry = H.start(ys,T.inputs(xs,ys,i,r,d,h,e,g))
  +v = D.run(s,xs,ys,R.At{i})
  %C.schedule(depth,links) : {W.observe(W.exec(_,entry,m)) == D.value(v) : S.Value}
  publish(ys,W.exec(C.code(s),entry,m),v,X.induction(s,True{},a,xs,ys,m,{==},X.plan(depth,links))(i,True{},W.BaseLocals{}))

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.search(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,xs) ==
   G.eval(K.tree(),K.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +out = D.value(D.result(xs,ys,i))
  +target = G.eval(K.tree(),K.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.search(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,xs),
    out,target,linked(xs,ys,i,r,d,h,e,g,m,1n+S.rows(ys),1n+S.rows(xs)),
    Equal.sym(S.Value,target,out,Q.source(S.Modulo{m},xs,ys,i)))
