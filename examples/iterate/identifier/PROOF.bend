import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Identifier.bend as D
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Sequence.bend as Q

def step(+left: S.Value, +i: Nat, +rest: S.Value,
         f: @+a:S.Value -> @+b:S.Value -> S.Value,
         ih: {f(S.word(0n),S.word(1n+i)) == rest : S.Value}) ->
  {S.resume(S.bind(left,+x => S.choose(D.invalid(x),S.bit(False{}),
       S.Good{S.Pair{S.Word{0n},S.Word{1n+i}}})),f) ==
   S.bind(left,+x => S.choose(D.invalid(x),S.bit(False{}),rest)) : S.Value}:
  match left:
    case S.Fault{}:
      {==}
    case S.Good{x}:
      Q.branch(D.invalid(S.Good{x}),False{},S.Word{0n},i,rest,f,ih)

def outside(lo: Nat, hi: Nat) -> G.Expr:
  G.Not{G.Binary{S.And{},G.Binary{S.Ge{},G.Name{1n},G.Integer{lo}},
                         G.Binary{S.Le{},G.Name{1n},G.Integer{hi}}}}

def copies(n: Nat) -> G.Expr:
  skip : G.Expr = G.Binary{S.Ne{},G.Name{1n},G.Integer{95n}}
  bad : G.Expr = G.Binary{S.And{},G.Binary{S.And{},G.Binary{S.And{},skip,outside(48n,57n)},
    outside(65n,90n)},outside(97n,122n)}
  body : G.Expr = G.Let{1n,G.Index{G.Name{0n},G.Name{2n}},
    G.If{bad,G.Block{G.Return{G.Boolean{False{}}}},
         G.Pair{G.Integer{0n},G.Endpoint{G.Integer{1n},G.Name{2n}}}}}
  G.copies(n,1n,2n,body,G.Return{G.Boolean{True{}}})

def translate(n: Nat, +i: Nat, +env: G.Env) ->
  {G.execute(copies(n),G.Bind{2n,S.word(i),env},S.Exact{}) ==
   Model.traverse(n,G.lookup(env,0n),i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +k = k
      +here : G.Env = G.Bind{2n,S.word(i),env}
      +a = G.lookup(env,0n)
      step(S.apply(~S.index,a,S.word(i)),i,Model.traverse(k,a,1n+i),
        +value => +pos => G.execute(copies(k),G.Bind{2n,pos,G.Bind{1n,value,here}},S.Exact{}),
        translate(k,1n+i,G.Bind{1n,S.word(0n),here}))

def head(+xs: List<&2,Nat>) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.count(xs),0n)),
    D.range(S.apply(~S.index,S.view(xs),S.word(0n)),48n,57n))

def value(+xs: List<&2,Nat>) -> S.Value:
  S.choose(head(xs),S.bit(False{}),Model.traverse(S.count(xs),S.view(xs),0n))

def raw(+xs: List<&2,Nat>) ->
  {value(xs) == G.eval(C.tree(),C.inputs(xs),S.Exact{}) : S.Value}:
  +n = S.count(xs)
  +base = C.inputs(xs)
  +loop = G.execute(copies(n),G.Bind{2n,S.word(0n),base},S.Exact{})
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) :
    {value(xs) == S.choose(head(xs),S.bit(False{}),S.choose(S.bit(_),loop,S.Fault{})) : S.Value}
  %Equal.sym(S.Value,loop,Model.traverse(n,S.view(xs),0n),translate(n,0n,base)) :
    {value(xs) == S.choose(head(xs),S.bit(False{}),_) : S.Value}
  {==}

def translation(+xs: List<&2,Nat>) ->
  {Model.run(xs) == S.predicate(G.eval(C.tree(),C.inputs(xs),S.Exact{})) : Maybe<&2,Bool>}:
  %raw(xs) : {Model.run(xs) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def scan(xs: List<&2,Nat>, i: Nat, n: Nat) -> S.Value:
  Model.traverse(n,S.view(xs),i)

def advance(+xs: List<&2,Nat>, +i: Nat, +x: Nat, +rest: List<&2,Nat>,
            found: {S.apply(~S.index,S.view(xs),S.word(i)) == S.word(x) : S.Value} & Q.After(1n+i,xs,rest),
            next: Q.After(1n+i,xs,rest) -> {scan(xs,1n+i,S.count(rest)) == S.bit(D.all(rest)) : S.Value}) ->
  {scan(xs,i,1n+S.count(rest)) == S.bit(D.all(x <> rest)) : S.Value}:
  (p,u) = found
  +first = S.apply(~S.index,S.view(xs),S.word(i))
  +tail = scan(xs,1n+i,S.count(rest))
  +answer = S.bit(D.all(x <> rest))
  %Equal.sym(S.Value,first,S.word(x),p) :
    {S.bind(_,+c => S.choose(D.invalid(c),S.bit(False{}),tail)) == answer : S.Value}
  %Equal.sym(S.Value,D.invalid(S.word(x)),S.bit(Bool.not(D.part(x))),D.tested(x)) :
    {S.choose(_,S.bit(False{}),tail) == answer : S.Value}
  %Equal.sym(S.Value,tail,S.bit(D.all(rest)),next(u)) :
    {S.choose(S.bit(Bool.not(D.part(x))),S.bit(False{}),_) == answer : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(Bool.not(D.part(x))),S.bit(False{}),S.bit(D.all(rest))),
     S.choose(S.bit(D.part(x)),S.bit(D.all(rest)),S.bit(False{})),
     Q.reverse(D.part(x),S.bit(D.all(rest)),S.bit(False{}))) : {_ == answer : S.Value}
  Q.proceed(D.part(x),D.all(rest))

def walk(rest: List<&2,Nat>, +xs: List<&2,Nat>, +i: Nat, at: Q.After(i,xs,rest)) ->
  {scan(xs,i,S.count(rest)) == S.bit(D.all(rest)) : S.Value}:
  match rest:
    case Nil{}:
      {==}
    case +x <> +r:
      advance(xs,i,x,r,Q.read(i,xs,x,r,at),h => walk(r,xs,1n+i,h))

def exact(xs: List<&2,Nat>) -> {value(xs) == S.bit(D.name(xs)) : S.Value}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      +data : List<&2,Nat> = x <> rest
      +loop = scan(data,0n,S.count(data))
      %Equal.sym(S.Value,D.range(S.word(x),48n,57n),S.bit(D.digit(x)),D.within(x,48n,57n)) :
        {S.choose(_,S.bit(False{}),loop) == S.bit(D.name(data)) : S.Value}
      %Equal.sym(S.Value,loop,S.bit(D.all(data)),walk(data,data,0n,{==})) :
        {S.choose(S.bit(D.digit(x)),S.bit(False{}),_) == S.bit(D.name(data)) : S.Value}
      D.first(D.digit(x),D.all(data))

def L.lexical(xs):
  +xs = xs
  %exact(xs) : {Model.run(xs) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs):
  +xs = xs
  (D.name(xs),L.lexical(xs))
