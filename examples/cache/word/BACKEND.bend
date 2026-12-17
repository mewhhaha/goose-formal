import Base
import ./PROOF.bend as P
import ./CacheInline.bend as I
import ./SelectedFlow.bend as F
import ./CacheFrame.bend as A
import ./CacheRound.bend as C
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Goose.bend as G
import ./Capture.bend as Q
import ./CallPath.bend as H

def root() -> W.Code:
  A.body(Target.code())

def entry() -> W.Code:
  root()

def body() -> W.Code:
  A.body(A.after(23n,entry()))

def tail() -> W.Code:
  A.after(24n,entry())

def last() -> W.Code:
  A.after(157n,body())

def given(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat) -> W.Locals:
  A.put(Target.inputs(a,b,c,d,k,v,r),8n,v)

def initial(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,v: Nat,r: Nat) -> W.Flow:
  A.step(Target.inputs(a,b,c,d,k,v,r),I.fields(a,b,c,d,k))

def ready(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat) -> W.Flow:
  I.ready(a,b,c,d,k,v,r,given(a,b,c,d,k,v,r))

def mid(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat) -> W.Flow:
  I.mid(11n,a,b,c,d,k,v,r,given(a,b,c,d,k,v,r))

def prefix(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat,+m: Nat,+sub: W.Code,+post: W.Code) ->
  {F.path(W.exec(A.take(23n,entry(),W.Block{sub,post}),initial(a,b,c,d,k,v,r),m)) ==
   F.path(I.outside(post,W.exec(sub,ready(a,b,c,d,k,v,r),m),m)) : W.Flow}:
  {==}

def first(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat,+m: Nat,+rest: W.Code) ->
  {F.path(W.exec(A.take(157n,body(),rest),ready(a,b,c,d,k,v,r),m)) ==
   F.path(W.exec(rest,mid(a,b,c,d,k,v,r),m)) : W.Flow}:
  {==}

def finish(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat,+m: Nat) ->
  {I.end(I.outside(tail(),W.exec(last(),mid(a,b,c,d,k,v,r),m),m),m) ==
   S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  {==}

def rebuilt() -> W.Code:
  A.take(23n,entry(),W.Block{A.take(157n,body(),last()),tail()})

def run_entry(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat,+m: Nat) ->
  {F.path(W.exec(rebuilt(),initial(a,b,c,d,k,v,r),m)) ==
   F.path(I.outside(tail(),W.exec(last(),mid(a,b,c,d,k,v,r),m),m)) : W.Flow}:
  +sub = A.take(157n,body(),last())
  I.glue(tail(),W.exec(rebuilt(),initial(a,b,c,d,k,v,r),m),
    W.exec(sub,ready(a,b,c,d,k,v,r),m),W.exec(last(),mid(a,b,c,d,k,v,r),m),m,
    prefix(a,b,c,d,k,v,r,m,sub,tail()),first(a,b,c,d,k,v,r,m,last()))

def machine(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+r: Nat,+m: Nat) ->
  {W.run(Target.code(),Target.inputs(a,b,c,d,k,v,r),m) ==
   S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  +x = W.exec(rebuilt(),initial(a,b,c,d,k,v,r),m)
  +y = I.outside(tail(),W.exec(last(),mid(a,b,c,d,k,v,r),m),m)
  Equal.trans(S.Value,I.end(x,m),I.end(y,m),S.Good{C.absorb(a,b,c,d,k,v)},
    H.result(W.End{},x,y,m,run_entry(a,b,c,d,k,v,r,m)),finish(a,b,c,d,k,v,r,m))

def Target.execution(a,b,c,d,k,v,r,m):
  +a = a
  +b = b
  +c = c
  +d = d
  +k = k
  +v = v
  +r = r
  +m = m
  +out : S.Value = S.Good{C.absorb(a,b,c,d,k,v)}
  +code = G.eval(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Modulo{m})
  Equal.trans(S.Value,W.run(Target.code(),Target.inputs(a,b,c,d,k,v,r),m),out,code,
    machine(a,b,c,d,k,v,r,m),Equal.sym(S.Value,code,out,P.source(a,b,c,d,k,v,S.Modulo{m})))
