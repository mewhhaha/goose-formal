import Base
import ./Refine.bend as D
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Requires.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TableRoles.bend as R
import ./Token.bend as T
import ./VisitSource.bend as P
import ./WalkAgreement.bend as A

def guarded() -> G.Expr:
  A.part(K.enforce(L.body(),E.rules()),2n)

def checked(n: Nat) -> G.Expr:
  G.walk(n,L.slot(),A.body(0n),A.body(1n),guarded(),A.body(3n),A.body(4n))

def hit(+env: G.Env) -> Type:
  {G.execute(guarded(),env,S.Exact{}) == G.execute(A.body(2n),env,S.Exact{}) : S.Value}

def use(-P: Type, -Q: Type, both: P & P, f: P -> P -> Q) -> Q:
  (a,b) = both
  f(a,b)

def equal(n: Nat, +env: G.Env, +v: S.Value, ok: hit(env)) ->
  {G.execute(checked(n),G.Bind{L.slot(),v,env},S.Exact{}) ==
    G.execute(A.loop(n),G.Bind{L.slot(),v,env},S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +scope : G.Env = G.Bind{L.slot(),v,env}
      +step = A.read(env,v)
      +next : G.Env = G.Bind{L.slot(),step,scope}
      use(hit(env),{G.execute(checked(1n+k),scope,S.Exact{}) == G.execute(A.loop(1n+k),scope,S.Exact{}) : S.Value},
        D.duplicate(S.Value,G.execute(guarded(),env,S.Exact{}),G.execute(A.body(2n),env,S.Exact{}),ok),
        once => more =>
      %equal(k,scope,step,more) :
        {G.execute(checked(1n+k),scope,S.Exact{}) == A.round(env,v,_) : S.Value}
      %once :
        {G.execute(checked(1n+k),scope,S.Exact{}) ==
          S.choose(G.execute(A.body(0n),scope,S.Exact{}),
            S.choose(G.execute(A.body(1n),scope,S.Exact{}),_,
              S.seq(step,G.execute(checked(k),next,S.Exact{}))),G.execute(A.body(4n),scope,S.Exact{})) : S.Value}
      {==})

def run(checked: G.Expr, +env: G.Env, i: Nat) -> S.Value:
  G.execute(checked,G.Bind{L.slot(),S.word(i),env},S.Exact{})

def skip(+sign: Cmp, +a: S.Value, +b: S.Value, +c: S.Value, neg: {sign == LT{} : Cmp}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),a,c) == S.choose(S.bit(Cmp.is_ge(sign)),b,c) : S.Value}:
  %Equal.sym(Cmp,sign,LT{},neg) :
    {S.choose(S.bit(Cmp.is_ge(_)),a,c) == S.choose(S.bit(Cmp.is_ge(_)),b,c) : S.Value}
  {==}

def loop(+env: G.Env, found: G.Expr, rest: G.Expr) -> S.Value:
  S.choose(G.execute(A.body(1n),env,S.Exact{}),G.execute(found,env,S.Exact{}),
    S.bind(G.execute(A.body(3n),env,S.Exact{}),+v => G.execute(rest,G.Bind{L.slot(),v,env},S.Exact{})))

def agree(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          ok: {P.allowed(xs,ys,i) == S.bit(True{}) : S.Value}) ->
  {run(checked(1n+S.rows(xs)),L.inputs(xs,ys,i),i) ==
   run(A.loop(1n+S.rows(xs)),L.inputs(xs,ys,i),i) : S.Value}:
  +n = S.rows(xs)
  +env = L.inputs(xs,ys,i)
  +scope : G.Env = G.Bind{L.slot(),S.word(i),env}
  P.admit({run(checked(1n+n),env,i) == run(A.loop(1n+n),env,i) : S.Value},
    Z.compare(i,0n),Nat.is_lt(i,n),Nat.is_lt(i,S.rows(ys)),P.chain(1n+n,xs,Nil{},i),
    T.yes(P.allowed(xs,ys,i),ok),
    neg => skip(Z.compare(i,0n),loop(scope,guarded(),checked(n)),loop(scope,A.body(2n),A.loop(n)),
      G.execute(A.body(4n),scope,S.Exact{}),neg),
    ready => path => equal(1n+n,env,S.word(i),R.required(False{},R.pre(xs,ys,i),i,R.program(xs,ys,i),ready)))
