import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Target.bend as T
import ./DepthCall.bend as D
import ./FloatTreeCall.bend as C
import ./LiteralResult.bend as LR
import ./PROOF.bend as User

def joint(+x: C.Table,+t: C.Table,+y: C.Table,+r: Nat,+m: Nat,+i: Nat,+d: Nat,n: Nat) ->
  {D.see(True{},D.at(C.child(n,t),D.ready(C.args(True{},C.record(C.here(x,t,y,r,m)),i,d,W.BaseLocals{})),C.run(C.here(x,t,y,r,m)))) ==
   User.rec(False{},n,C.policy(C.here(x,t,y,r,m)),C.source(C.here(x,t,y,r,m)),S.word(i),S.word(d),G.EmptyEnv{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +f:
      +c = C.here(x,t,y,r,m)
      +b : W.Locals = W.BaseLocals{}
      +code = User.rec(False{},1n+f,C.policy(c),C.source(c),S.word(i),S.word(d),G.EmptyEnv{})
      %Equal.sym(S.Value,code,C.value(1n+f,c,i,d),User.raw(False{},1n+f,C.policy(c),C.source(c),S.word(i),S.word(d),G.EmptyEnv{})) :
        {D.see(True{},D.at(C.linked(c,C.child(f,t)),D.ready(C.args(True{},C.record(c),i,d,b)),C.run(c))) == _ : S.Value}
      C.level(True{},c,C.child(f,t),i,d,b,f,+id => +b => C.asked(x,t,y,r,m,id,b),
        +j => C.inner(f,x,t,y,r,m,j,C.deeper(d),W.shared(b)),+j => C.inner(f,x,t,y,r,m,j,C.deeper(d),W.shared(b)),
        +j => C.inner(f,x,t,y,r,m,j,C.deeper(d),W.shared(b)))

def T.execution(xs,ts,ys,node,depth,r,p,h,u,g,q,o,m):
  +xs = xs
  +x : C.Table = C.Of{xs,p,h}
  +t : C.Table = C.Of{ts,u,g}
  +y : C.Table = C.Of{ys,q,o}
  +i = S.bits64(node)
  +d = S.bits64(depth)
  +r = r
  +m = m
  +c = C.here(x,t,y,r,m)
  +n = S.after_known(S.rows(xs),66n)
  %Equal.trans(Nat,n,66n,S.allowed(64n,S.word(i)),Equal.sym(Nat,66n,n,LR.waited(S.rows(xs),66n)),LR.counted(i)) :
    {D.see(True{},D.at(C.child(n,t),D.ready(C.args(True{},C.record(c),i,d,W.BaseLocals{})),C.run(c))) ==
     User.rec(False{},_,C.policy(c),C.source(c),S.word(i),S.word(d),G.EmptyEnv{}) : S.Value}
  joint(x,t,y,r,m,i,d,n)
