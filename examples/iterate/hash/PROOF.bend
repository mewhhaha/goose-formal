import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Hash.bend as H
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Sequence.bend as Q

def update(h: S.Value, x: S.Value) -> S.Value:
  S.binary(S.Multiply{32n},S.Exact{},S.binary(S.BitXor{32n},S.Exact{},h,S.widen_unsigned(x)),
           S.literal32([19n,3n,0n,8n]))

def copies(n: Nat) -> G.Expr:
  xor : G.Expr = G.Binary{S.BitXor{32n},G.Name{1n},G.WidenUnsigned{8n,32n,G.Name{2n}}}
  change : G.Expr = G.Binary{S.Multiply{32n},xor,G.Literal32{[19n,3n,0n,8n]}}
  body : G.Expr = G.Let{2n,G.Index{G.Name{0n},G.Name{3n}},
                        G.Pair{change,G.Endpoint{G.Integer{1n},G.Name{3n}}}}
  G.copies(n,1n,3n,body,G.Return{G.WidenUnsigned{32n,64n,G.Name{1n}}})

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
      +h = G.lookup(env,1n)
      Q.carry(S.apply(~S.index,a,S.word(i)),i,+v => update(h,v),
        +value => +pos => G.execute(copies(k),G.Bind{3n,pos,G.Bind{1n,value,here}},S.Exact{}),
        +value => Model.traverse(k,a,value,1n+i),
        +value => translate(k,1n+i,G.Bind{1n,value,here}))

def translation(+xs: List<&2,Nat>) ->
  {Model.run(xs) == G.eval(C.tree(),C.inputs(xs),S.Exact{}) : S.Value}:
  +n = S.count(xs)
  +base : G.Env = G.Bind{1n,S.literal32([69n,59n,114n,8n,8n]),C.inputs(xs)}
  +loop = G.execute(copies(n),G.Bind{3n,S.word(0n),base},S.Exact{})
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) :
    {Model.run(xs) == S.choose(S.bit(_),loop,S.Fault{}) : S.Value}
  Equal.sym(S.Value,loop,Model.run(xs),translate(n,0n,base))

def scan(xs: List<&2,Nat>, i: Nat, n: Nat, h: List<&2,Bool>) -> S.Value:
  Model.traverse(n,S.view(xs),S.Good{S.Flags{h}},i)

def sum(rest: List<&2,Nat>, h: List<&2,Bool>) -> S.Value:
  S.word(B.value(H.encoded(rest,32n,H.prime_bits(),h)))

def advance(+xs: List<&2,Nat>, +i: Nat, +x: Nat, +rest: List<&2,Nat>, +h: List<&2,Bool>,
            found: {S.apply(~S.index,S.view(xs),S.word(i)) == S.word(x) : S.Value} & Q.After(1n+i,xs,rest),
            next: @+v:List<&2,Bool> -> Q.After(1n+i,xs,rest) ->
              {scan(xs,1n+i,S.count(rest),v) == sum(rest,v) : S.Value}) ->
  {scan(xs,i,1n+S.count(rest),h) == sum(x <> rest,h) : S.Value}:
  (p,u) = found
  +first = S.apply(~S.index,S.view(xs),S.word(i))
  %Equal.sym(S.Value,first,S.word(x),p) :
    {S.bind(_,+c => S.bind(update(S.Good{S.Flags{h}},c),
      +v => Model.traverse(S.count(rest),S.view(xs),v,1n+i))) == sum(x <> rest,h) : S.Value}
  next(H.push(32n,H.prime_bits(),h,x),u)

def walk(rest: List<&2,Nat>, +xs: List<&2,Nat>, +i: Nat, +h: List<&2,Bool>, at: Q.After(i,xs,rest)) ->
  {scan(xs,i,S.count(rest),h) == sum(rest,h) : S.Value}:
  match rest:
    case Nil{}:
      {==}
    case +x <> +r:
      advance(xs,i,x,r,h,Q.read(i,xs,x,r,at),+v => p => walk(r,xs,1n+i,v,p))

def L.fnv1a(xs):
  +xs = xs
  %H.representation(xs,32n,H.prime_bits(),H.seed_bits()) :
    {Model.run(xs) == S.word(_) : S.Value}
  walk(xs,xs,0n,H.seed_bits(),{==})

def L.chunks(xs,ys):
  +xs = xs
  +ys = ys
  %H.extend(xs,ys,32n,B.value(H.prime_bits()),B.value(H.seed_bits())) :
    {Model.run(List.append(&2,Nat,xs,ys)) == S.word(_) : S.Value}
  L.fnv1a(List.append(&2,Nat,xs,ys))

def returned(+v: S.Value, +x: Nat, p: {v == S.word(x) : S.Value}) ->
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value}):
  (S.Word{x},p)

def Safety.total(xs):
  +xs = xs
  returned(Model.run(xs),H.fold(xs,32n,B.value(H.prime_bits()),B.value(H.seed_bits())),L.fnv1a(xs))
