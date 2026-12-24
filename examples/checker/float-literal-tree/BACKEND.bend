import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Target.bend as T
import ./DepthCall.bend as D
import ./FloatTree.bend as F
import ./FloatLiteralTree.bend as Q
import ./FloatLiteralCall.bend as C
import ./FloatLiteralWalk.bend as K
import ./LiteralResult.bend as LR
import ./PROOF.bend as User

# The generated code with its two recursive queries bound. The integer
# check and the check itself share one number of calls.
def body(+c: C.Site) -> W.Code:
  W.attached(T.code(),[W.Query{T.target562(),3n,C.calls(c)}],C.visits(c))

def grafted(+c: C.Site,+k: W.Code) -> {W.relink_as(body(c),T.recursion(),3n,k,C.visits(c)) == C.linked(K.here(c),k) : W.Code}:
  {==}

def descended(f: Nat,+c: C.Site) -> {W.descend_as(f,C.visits(c),T.recursion(),3n,body(c)) == K.child(f,c) : W.Code}:
  match f:
    case 0n: {==}
    case 1n+ +g:
      %Equal.sym(W.Code,W.descend_as(g,C.visits(c),T.recursion(),3n,body(c)),K.child(g,c),descended(g,c)) :
        {W.relink_as(body(c),T.recursion(),3n,_,C.visits(c)) == K.child(1n+g,c) : W.Code}
      grafted(c,K.child(g,c))

def counted(+n: Nat,+i: S.Value,+d: S.Value,+p: S.Policy,+r: S.Value,size: {S.allowed(64n,i) == n : Nat}) ->
  {Q.walk(n,n,p,r,i,d) == User.rec(False{},i,d,S.allowed(64n,i),p,r,i,d,G.EmptyEnv{}) : S.Value}:
  %size : {Q.walk(_,_,p,r,i,d) == User.rec(False{},i,d,S.allowed(64n,i),p,r,i,d,G.EmptyEnv{}) : S.Value}
  Equal.sym(S.Value,User.rec(False{},i,d,S.allowed(64n,i),p,r,i,d,G.EmptyEnv{}),Q.walk(S.allowed(64n,i),S.allowed(64n,i),p,r,i,d),
    User.raw(False{},i,d,S.allowed(64n,i),p,r,i,d,G.EmptyEnv{}))

def joint(+c: C.Site,+i: Nat,+d: Nat,+size: {S.allowed(64n,S.word(i)) == C.calls(c) : Nat}) ->
  {D.see(True{},D.at(W.descend_as(C.calls(c),C.visits(c),T.recursion(),3n,body(c)),D.ready(C.args(True{},C.record(K.here(c)),i,d,W.BaseLocals{})),C.run(K.here(c)))) ==
   User.rec(False{},S.word(i),S.word(d),S.allowed(64n,S.word(i)),C.policy(c),C.source(c),S.word(i),S.word(d),G.EmptyEnv{}) : S.Value}:
  +n = C.calls(c)
  +want = User.rec(False{},S.word(i),S.word(d),S.allowed(64n,S.word(i)),C.policy(c),C.source(c),S.word(i),S.word(d),G.EmptyEnv{})
  %Equal.sym(W.Code,W.descend_as(n,C.visits(c),T.recursion(),3n,body(c)),K.child(n,c),descended(n,c)) :
    {D.see(True{},D.at(_,D.ready(C.args(True{},C.record(K.here(c)),i,d,W.BaseLocals{})),C.run(K.here(c)))) == want : S.Value}
  Equal.trans(S.Value,D.see(True{},D.at(K.child(n,c),D.ready(C.args(True{},C.record(K.here(c)),i,d,W.BaseLocals{})),C.run(K.here(c)))),
    K.value(n,K.here(c),i,d),want,K.entry(n,c,i,d,W.BaseLocals{}),counted(n,S.word(i),S.word(d),C.policy(c),C.source(c),size))

def T.execution(xs,ts,ys,node,depth,r,p,h,u,g,q,o,m):
  +xs = xs
  +ts = ts
  +i = S.bits64(node)
  +n = S.after_known(S.rows(xs),66n)
  joint(C.At{C.Of{xs,p,h},C.Of{ts,u,g},C.Of{ys,q,o},r,W.End{},n,m},i,S.bits64(depth),
    Equal.trans(Nat,S.allowed(64n,S.word(i)),66n,n,Equal.sym(Nat,66n,S.allowed(64n,S.word(i)),LR.counted(i)),LR.waited(S.rows(xs),66n)))
