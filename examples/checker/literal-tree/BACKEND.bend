import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Target.bend as T
import ./DepthCall.bend as D
import ./LiteralResult.bend as LR
import ./LiteralCall.bend as C
import ./PROOF.bend as User

def joint(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: Nat,+p: Nat,+h: Nat,+q: Nat,+g: Nat,+i: Nat,+d: Nat,+k: Nat,n: Nat) ->
  {D.see(True{},D.at(C.child(n,1n),D.ready(C.args(True{},C.record(xs,ys,r,p,h,q,g,C.Alone{}),i,d,W.BaseLocals{})),C.run(C.Per{k,1n}))) ==
   User.rec(n,D.policy(C.run(C.Per{k,1n})),LR.record(xs,ys),S.word(i),S.word(d),G.EmptyEnv{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +f:
      +o : C.Other = C.Alone{}
      +b : W.Locals = W.BaseLocals{}
      +m : C.Use = C.Per{k,1n}
      +source = User.rec(1n+f,D.policy(C.run(C.Per{k,1n})),LR.record(xs,ys),S.word(i),S.word(d),G.EmptyEnv{})
      %Equal.sym(S.Value,source,C.value(1n+f,xs,ys,i,d,m),User.raw(1n+f,D.policy(C.run(C.Per{k,1n})),LR.record(xs,ys),S.word(i),S.word(d),G.EmptyEnv{})) :
        {D.see(True{},D.at(C.linked(C.child(f,1n)),D.ready(C.args(True{},C.record(xs,ys,r,p,h,q,g,o),i,d,b)),C.run(C.Per{k,1n}))) == _ : S.Value}
      C.level(True{},C.child(f,1n),xs,ys,r,p,h,q,g,o,i,d,b,f,m,
        +j => C.nested(f,xs,ys,r,p,h,q,g,o,j,C.deeper(d),W.shared(b),m),+j => C.nested(f,xs,ys,r,p,h,q,g,o,j,C.deeper(d),W.shared(b),m),
        +j => C.nested(f,xs,ys,r,p,h,q,g,o,j,C.deeper(d),W.shared(b),m),+j => C.nested(f,xs,ys,r,p,h,q,g,o,j,C.deeper(d),W.shared(b),m))

def T.execution(xs,ys,node,depth,r,p,h,q,g,m):
  +xs = xs
  +ys = ys
  +i = S.bits64(node)
  +d = S.bits64(depth)
  +r = r
  +p = p
  +h = h
  +q = q
  +g = g
  +k = m
  +n = S.after_known(S.rows(xs),66n)
  %Equal.trans(Nat,n,66n,S.allowed(64n,S.word(i)),Equal.sym(Nat,66n,n,LR.waited(S.rows(xs),66n)),LR.counted(i)) :
    {D.see(True{},D.at(C.child(n,1n),D.ready(C.args(True{},C.record(xs,ys,r,p,h,q,g,C.Alone{}),i,d,W.BaseLocals{})),C.run(C.Per{k,1n}))) ==
     User.rec(_,D.policy(C.run(C.Per{k,1n})),LR.record(xs,ys),S.word(i),S.word(d),G.EmptyEnv{}) : S.Value}
  joint(xs,ys,r,p,h,q,g,i,d,k,n)
