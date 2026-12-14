import Base
import ./Bounds.bend as A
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

def scan(xs: List<&2,Nat>, ys: List<&2,Nat>, i: Nat, n: Nat) -> S.Value:
  Model.traverse(n,S.view(xs),S.view(ys),i)

def compared(+x: Nat, +y: Nat, +rest: Bool) ->
  {S.choose(S.bit(Nat.is_ne(x,y)),S.bit(False{}),S.bit(rest)) ==
   S.bit(Bool.and(Nat.is_eq(x,y),rest)) : S.Value}:
  +b = Nat.is_eq(x,y)
  Equal.trans(S.Value,S.choose(S.bit(Bool.not(b)),S.bit(False{}),S.bit(rest)),
    S.choose(S.bit(b),S.bit(rest),S.bit(False{})),S.bit(Bool.and(b,rest)),
    Q.reverse(b,S.bit(rest),S.bit(False{})),Q.proceed(b,rest))

def advance(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +i: Nat,
            +x: Nat, +a: List<&2,Nat>, +y: Nat, +b: List<&2,Nat>,
            left: {S.apply(~S.index,S.view(xs),S.word(i)) == S.word(x) : S.Value} & Q.After(1n+i,xs,a),
            right: {S.apply(~S.index,S.view(ys),S.word(i)) == S.word(y) : S.Value} & Q.After(1n+i,ys,b),
            next: Q.After(1n+i,xs,a) -> Q.After(1n+i,ys,b) ->
              {scan(xs,ys,1n+i,S.count(a)) == S.bit(Q.equal(a,b)) : S.Value}) ->
  {scan(xs,ys,i,1n+S.count(a)) == S.bit(Q.equal(x <> a,y <> b)) : S.Value}:
  (p,u) = left
  (q,v) = right
  +first = S.apply(~S.index,S.view(xs),S.word(i))
  +second = S.apply(~S.index,S.view(ys),S.word(i))
  +tail = scan(xs,ys,1n+i,S.count(a))
  +answer = S.bit(Q.equal(x <> a,y <> b))
  %Equal.sym(S.Value,first,S.word(x),p) :
    {S.bind(_,+c => S.choose(S.binary(S.Ne{},S.Exact{},c,second),S.bit(False{}),tail)) == answer : S.Value}
  %Equal.sym(S.Value,second,S.word(y),q) :
    {S.choose(S.binary(S.Ne{},S.Exact{},S.word(x),_),S.bit(False{}),tail) == answer : S.Value}
  %Equal.sym(S.Value,tail,S.bit(Q.equal(a,b)),next(u,v)) :
    {S.choose(S.bit(Nat.is_ne(x,y)),S.bit(False{}),_) == answer : S.Value}
  compared(x,y,Q.equal(a,b))

def walk(a: List<&2,Nat>, b: List<&2,Nat>, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +i: Nat,
         eq: A.Truth(Nat.is_eq(S.count(a),S.count(b))), left: Q.After(i,xs,a), right: Q.After(i,ys,b)) ->
  {scan(xs,ys,i,S.count(a)) == S.bit(Q.equal(a,b)) : S.Value}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} y <> t:
      match eq:
    case x <> r Nil{}:
      match eq:
    case +x <> +r +y <> +t:
      advance(xs,ys,i,x,r,y,t,Q.read(i,xs,x,r,left),Q.read(i,ys,y,t,right),
        u => v => walk(r,t,xs,ys,1n+i,eq,u,v))

def exact(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {S.choose(S.bit(Nat.is_ne(S.count(xs),S.count(ys))),S.bit(False{}),scan(xs,ys,0n,S.count(xs))) == S.bit(Q.equal(xs,ys)) : S.Value}:
  +b = Nat.is_eq(S.count(xs),S.count(ys))
  +body = scan(xs,ys,0n,S.count(xs))
  Equal.trans(S.Value,S.choose(S.bit(Bool.not(b)),S.bit(False{}),body),
    S.choose(S.bit(b),body,S.bit(False{})),S.bit(Q.equal(xs,ys)),
    Q.reverse(b,body,S.bit(False{})),
    Q.dispatch(b,Q.equal(xs,ys),body,p => Q.length(xs,ys,p),
               e => walk(xs,ys,xs,ys,0n,e,{==},{==})))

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
