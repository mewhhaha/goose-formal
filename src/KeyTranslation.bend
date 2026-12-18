import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Sequence.bend as Seq
import ./KeyHash.bend as K
import ./Window.bend as Win

# The inline call binds its view in slot 3, with hash, byte and
# relative index in slots 4, 5 and 6. Compare the two independently
# translated bodies for any offset, including a zero-length view.
def copies(n: Nat) -> G.Expr:
  xor : G.Expr = G.Binary{S.BitXor{32n},G.Name{4n},G.WidenUnsigned{8n,32n,G.Name{5n}}}
  change : G.Expr = G.Binary{S.Multiply{32n},xor,G.Literal32{[19n,3n,0n,8n]}}
  body : G.Expr = G.Let{5n,G.Index{G.Name{3n},G.Name{6n}},
                        G.Pair{change,G.Endpoint{G.Integer{1n},G.Name{6n}}}}
  G.copies(n,4n,6n,body,G.Return{G.WidenUnsigned{32n,64n,G.Name{4n}}})

def translate(n: Nat, +i: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(copies(n),G.Bind{6n,S.word(i),env},p) ==
   M.traverse1(n,G.lookup(env,3n),G.lookup(env,4n),i) : S.Value}:
  match n p:
    case 0n _: {==}
    case 1n+ +k S.Exact{}:
      +here : G.Env = G.Bind{6n,S.word(i),env}
      +a = G.lookup(env,3n)
      +h = G.lookup(env,4n)
      Seq.carry(S.apply(~S.index,a,S.word(i)),i,+v => K.update(h,v),
        +value => +pos => G.execute(copies(k),G.Bind{6n,pos,G.Bind{4n,value,here}},S.Exact{}),
        +value => M.traverse1(k,a,value,1n+i),
        +value => translate(k,1n+i,G.Bind{4n,value,here},S.Exact{}))
    case 1n+ +k S.Modulo{+m}:
      +here : G.Env = G.Bind{6n,S.word(i),env}
      +a = G.lookup(env,3n)
      +h = G.lookup(env,4n)
      Seq.carry(S.apply(~S.index,a,S.word(i)),i,+v => K.update(h,v),
        +value => +pos => G.execute(copies(k),G.Bind{6n,pos,G.Bind{4n,value,here}},S.Modulo{m}),
        +value => M.traverse1(k,a,value,1n+i),
        +value => translate(k,1n+i,G.Bind{4n,value,here},S.Modulo{m}))

def call(+v: S.Value, +env: G.Env, p: S.Policy) -> S.Value:
  +base : G.Env = G.Bind{3n,v,env}
  S.seq(v,G.execute(G.expand(C.body1(),base),base,p))

def view(+a: Win.Range, +env: G.Env, +p: S.Policy) ->
  {call(Win.view(a),env,p) == M.callee0(Win.view(a)) : S.Value}:
  +n = Win.size(a)
  +base : G.Env = G.Bind{4n,S.literal32([69n,59n,114n,8n,8n]),G.Bind{3n,Win.view(a),env}}
  +loop = G.execute(copies(n),G.Bind{6n,S.word(0n),base},p)
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Seq.reflexive(n)) :
    {S.choose(S.bit(_),loop,S.Fault{}) == M.callee0(Win.view(a)) : S.Value}
    translate(n,0n,base,p)

def range(+a: Win.Range, +good: Bool, +big: Bool, +env: G.Env, +p: S.Policy) ->
  {call(S.within(big,S.within(good,Win.view(a))),env,p) ==
   M.callee0(S.within(big,S.within(good,Win.view(a)))) : S.Value}:
  match good big:
    case True{} True{}: view(a,env,p)
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}
