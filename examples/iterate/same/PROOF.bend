import Base
import ./Bounds.bend as A
import ./ByteMatch.bend as B
import ./Each.bend as E
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Refine.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Sequence.bend as Q

def step(+left: S.Value, +right: S.Value, +i: Nat, +rest: S.Value,
         f: @+a:S.Value -> @+b:S.Value -> S.Value,
         ih: {f(S.word(0n),S.word(1n+i)) == rest : S.Value}) ->
  {S.resume(S.bind(left,+x => S.choose(S.binary(S.Ne{},S.Exact{},x,right),
       S.bit(False{}),S.Good{S.Pair{S.Word{0n},S.Word{1n+i}}})),f) ==
   S.bind(left,+x => S.choose(S.binary(S.Ne{},S.Exact{},x,right),S.bit(False{}),rest)) : S.Value}:
  match left:
    case S.Fault{}:
      {==}
    case S.Good{x}:
      Q.branch(S.binary(S.Ne{},S.Exact{},S.Good{x},right),False{},S.Word{0n},i,rest,f,ih)

def body() -> G.Expr:
  G.Let{2n,G.Index{G.Name{0n},G.Name{3n}},
    G.If{G.Binary{S.Ne{},G.Name{2n},G.Index{G.Name{1n},G.Name{3n}}},
         G.Block{G.Return{G.Boolean{False{}}}},
         G.Pair{G.Integer{0n},G.Endpoint{G.Integer{1n},G.Name{3n}}}}}

def copies(n: Nat) -> G.Expr:
  G.copies(n,2n,3n,body(),G.Return{G.Boolean{True{}}})

def translate(n: Nat, +i: Nat, +env: G.Env) ->
  {G.execute(copies(n),G.Bind{3n,S.word(i),env},S.Exact{}) ==
   Model.traverse(n,G.lookup(env,0n),G.lookup(env,1n),i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +k = k
      +here : G.Env = G.Bind{3n,S.word(i),env}
      +a = G.lookup(env,0n)
      +b = G.lookup(env,1n)
      step(S.apply(~S.index,a,S.word(i)),S.apply(~S.index,b,S.word(i)),i,Model.traverse(k,a,b,1n+i),
        +value => +pos => G.execute(copies(k),G.Bind{3n,pos,G.Bind{2n,value,here}},S.Exact{}),
        translate(k,1n+i,G.Bind{2n,S.word(0n),here}))

def value(+xs: List<&2,Nat>, +ys: List<&2,Nat>) -> S.Value:
  S.choose(S.bit(Nat.is_ne(S.count(xs),S.count(ys))),S.bit(False{}),
    Model.traverse(S.count(xs),S.view(xs),S.view(ys),0n))

def raw(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {value(xs,ys) == G.eval(C.tree(),C.inputs(xs,ys),S.Exact{}) : S.Value}:
  +n = S.count(xs)
  +different = S.bit(Nat.is_ne(n,S.count(ys)))
  +base = C.inputs(xs,ys)
  +loop = G.execute(copies(n),G.Bind{3n,S.word(0n),base},S.Exact{})
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) :
    {value(xs,ys) == S.choose(different,S.bit(False{}),
       S.choose(S.bit(_),loop,S.Fault{})) : S.Value}
  %Equal.sym(S.Value,loop,Model.traverse(n,S.view(xs),S.view(ys),0n),translate(n,0n,base)) :
    {value(xs,ys) == S.choose(different,S.bit(False{}),_) : S.Value}
  {==}

def translation(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {Model.run(xs,ys) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys),S.Exact{})) : Maybe<&2,Bool>}:
  %raw(xs,ys) : {Model.run(xs,ys) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def exact(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {value(xs,ys) == S.bit(Q.equal(xs,ys)) : S.Value}:
  +x = S.view(xs)
  +y = S.view(ys)
  Equal.trans(S.Value,value(xs,ys),E.plain(x,y),S.bit(Q.equal(xs,ys)),
    E.shallow(~Model.traverse,~(+a => +b => +i => {==}),~(+n => +a => +b => +i => {==}),x,y),
    B.exact(xs,ys))

def L.compare(xs,ys):
  +xs = xs
  +ys = ys
  %exact(xs,ys) : {Model.run(xs,ys) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.identical(xs):
  +xs = xs
  %Q.same(xs) : {Model.run(xs,xs) == Some{_} : Maybe<&2,Bool>}
  L.compare(xs,xs)

def Accepted(x: Maybe<&2,Bool>) -> Type:
  match x:
    case Some{b}:
      A.Truth(b)
    case None{}:
      Empty

def L.only(xs,ys,yes):
  +xs = xs
  +ys = ys
  Q.reflect(xs,ys,
    %L.compare(xs,ys) : Accepted(_)
    %Equal.sym(Maybe<&2,Bool>,Model.run(xs,ys),Some{True{}},yes) : Accepted(_)
    Unit{})

def Safety.total(xs,ys):
  +xs = xs
  +ys = ys
  (Q.equal(xs,ys),L.compare(xs,ys))
