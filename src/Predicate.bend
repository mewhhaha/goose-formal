import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q

# A typed source fragment. Every comparison reads the sole parameter,
# and the right operand is an integer literal or a resolved constant.
type Literal is Data:
  Plain{n: Nat}
  Named{slot: Nat, n: Nat}

type Relation is Data:
  EqualTo{}
  Differs{}
  Below{}
  AtMost{}
  Above{}
  AtLeast{}
  SignedBelow{}
  SignedAtMost{}
  SignedAbove{}
  SignedAtLeast{}

type Expr is Data:
  Truth{value: Bool}
  Compare{op: Relation, right: Literal}
  Both{left: Expr, right: Expr}
  Either{left: Expr, right: Expr}

def number(lit: Literal) -> Nat:
  match lit:
    case Plain{n}: n
    case Named{slot,n}: n

def compare(op: Relation, x: Nat, k: Nat) -> Bool:
  match op:
    case EqualTo{}: Nat.is_eq(x,k)
    case Differs{}: Nat.is_ne(x,k)
    case Below{}: Nat.is_lt(x,k)
    case AtMost{}: Nat.is_le(x,k)
    case Above{}: Nat.is_gt(x,k)
    case AtLeast{}: Nat.is_ge(x,k)
    case SignedBelow{}: Cmp.is_lt(Z.compare(x,k))
    case SignedAtMost{}: Cmp.is_le(Z.compare(x,k))
    case SignedAbove{}: Cmp.is_gt(Z.compare(x,k))
    case SignedAtLeast{}: Cmp.is_ge(Z.compare(x,k))

def meaning(e: Expr, +x: Nat) -> Bool:
  match e:
    case Truth{b}: b
    case Compare{op,k}: compare(op,x,number(k))
    case Both{a,b}: Bool.and(meaning(a,x),meaning(b,x))
    case Either{a,b}: Bool.or(meaning(a,x),meaning(b,x))

def literal(k: Literal) -> G.Expr:
  match k:
    case Plain{n}: G.Integer{n}
    case Named{slot,n}: G.Constant{slot,n}

def operator(op: Relation) -> S.Op:
  match op:
    case EqualTo{}: S.Eq{}
    case Differs{}: S.Ne{}
    case Below{}: S.Lt{}
    case AtMost{}: S.Le{}
    case Above{}: S.Gt{}
    case AtLeast{}: S.Ge{}
    case SignedBelow{}: S.SignedLt{}
    case SignedAtMost{}: S.SignedLe{}
    case SignedAbove{}: S.SignedGt{}
    case SignedAtLeast{}: S.SignedGe{}

def lower(e: Expr) -> G.Expr:
  match e:
    case Truth{b}: G.Boolean{b}
    case Compare{op,k}: G.Binary{operator(op),G.Name{0n},literal(k)}
    case Both{a,b}: G.Binary{S.And{},lower(a),lower(b)}
    case Either{a,b}: G.Binary{S.Or{},lower(a),lower(b)}

def env(x: Nat) -> G.Env:
  G.Bind{0n,S.word(x),G.EmptyEnv{}}

def numeral(+k: Literal, x: Nat) ->
  {G.execute(literal(k),env(x),S.Exact{}) == S.word(number(k)) : S.Value}:
  match k:
    case Plain{n}: {==}
    case Named{slot,n}: {==}

def tested(+op: Relation, +x: Nat, +n: Nat) ->
  {S.binary(operator(op),S.Exact{},S.word(x),S.word(n)) == S.bit(compare(op,x,n)) : S.Value}:
  match op:
    case EqualTo{}: {==}
    case Differs{}: {==}
    case Below{}: {==}
    case AtMost{}: {==}
    case Above{}: {==}
    case AtLeast{}: {==}
    case SignedBelow{}: {==}
    case SignedAtMost{}: {==}
    case SignedAbove{}: {==}
    case SignedAtLeast{}: {==}

def run(e: Expr, x: Nat) -> S.Value:
  G.execute(lower(e),env(x),S.Exact{})

law correct:
  for +e: Expr
  for +x: Nat
  {run(e,x) == S.bit(meaning(e,x)) : S.Value}

def correct(e,x):
  match e:
    case Truth{b}:
      {==}
    case Compare{+op,+k}:
      +x = x
      %Equal.sym(S.Value,G.execute(literal(k),env(x),S.Exact{}),S.word(number(k)),numeral(k,x)) :
        {S.binary(operator(op),S.Exact{},S.word(x),_) == S.bit(compare(op,x,number(k))) : S.Value}
      tested(op,x,number(k))
    case Both{+a,+b}:
      +x = x
      %Equal.sym(S.Value,run(a,x),S.bit(meaning(a,x)),correct(a,x)) :
        {S.binary(S.And{},S.Exact{},_,run(b,x)) == S.bit(meaning(Both{a,b},x)) : S.Value}
      %Equal.sym(S.Value,run(b,x),S.bit(meaning(b,x)),correct(b,x)) :
        {S.binary(S.And{},S.Exact{},S.bit(meaning(a,x)),_) == S.bit(meaning(Both{a,b},x)) : S.Value}
      Q.conjunction(meaning(a,x),meaning(b,x))
    case Either{+a,+b}:
      +x = x
      %Equal.sym(S.Value,run(a,x),S.bit(meaning(a,x)),correct(a,x)) :
        {S.binary(S.Or{},S.Exact{},_,run(b,x)) == S.bit(meaning(Either{a,b},x)) : S.Value}
      %Equal.sym(S.Value,run(b,x),S.bit(meaning(b,x)),correct(b,x)) :
        {S.binary(S.Or{},S.Exact{},S.bit(meaning(a,x)),_) == S.bit(meaning(Either{a,b},x)) : S.Value}
      Q.disjunction(meaning(a,x),meaning(b,x))
