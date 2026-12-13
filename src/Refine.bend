import Base
import ./Semantics.bend as S
import ./Goose.bend as G

# The exact evaluator may reject a computation the wrapping evaluator
# defines. Whenever it succeeds, the latter must give the very same value.
def Refines(x: S.Value, y: S.Value) -> Type:
  match x:
    case S.Fault{}:
      Unit
    case v:
      {v == y : S.Value}

def refl(v: S.Value) -> Refines(v, v):
  match v:
    case S.Fault{}:
      Unit{}
    case S.Bit{b}:
      {==}
    case S.Word{w}:
      {==}

def invert(a: S.Value, b: S.Value, p: Refines(a, b)) -> Refines(S.invert(a), S.invert(b)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Word{n}:
      Unit{}
    case S.Bit{x}:
      %p : Refines(S.invert(S.Bit{x}), S.invert(_))
      {==}

def choose(
  a: S.Value, b: S.Value, y: S.Value, z: S.Value, u: S.Value, v: S.Value,
  p: Refines(a, b), t: Refines(y, z), f: Refines(u, v)
) -> Refines(S.choose(a, y, u), S.choose(b, z, v)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Word{n}:
      Unit{}
    case S.Bit{True{}}:
      %p : Refines(y, S.choose(_, z, v))
      t
    case S.Bit{False{}}:
      %p : Refines(u, S.choose(_, z, v))
      f

def logic(
  op: S.Op, x: Bool, a: S.Value, b: S.Value, p: Refines(a, b)
) -> Refines(S.logic(op, x, a), S.logic(op, x, b)):
  match op x:
    case S.And{} False{}:
      {==}
    case S.And{} True{}:
      p
    case S.Or{} True{}:
      {==}
    case S.Or{} False{}:
      p
    case S.Eq{} _:
      Unit{}
    case S.Ne{} _:
      Unit{}
    case S.Lt{} _:
      Unit{}
    case S.Gt{} _:
      Unit{}
    case S.Le{} _:
      Unit{}
    case S.Ge{} _:
      Unit{}
    case S.Sub{} _:
      Unit{}

def subtract(
  ok: Bool, m: Nat, a: Nat, b: Nat
) -> Refines(S.subtract(ok, S.Exact{}, a, b), S.subtract(ok, S.Modulo{m}, a, b)):
  match ok:
    case True{}:
      {==}
    case False{}:
      Unit{}

def arithmetic(
  op: S.Op, m: Nat, +a: Nat, +b: Nat
) -> Refines(S.arithmetic(op, S.Exact{}, a, b), S.arithmetic(op, S.Modulo{m}, a, b)):
  match op:
    case S.Sub{}:
      subtract(Nat.is_le(b, a), m, a, b)
    case S.And{}:
      Unit{}
    case S.Or{}:
      Unit{}
    case S.Eq{}:
      {==}
    case S.Ne{}:
      {==}
    case S.Lt{}:
      {==}
    case S.Gt{}:
      {==}
    case S.Le{}:
      {==}
    case S.Ge{}:
      {==}

def right(
  op: S.Op, m: Nat, x: Nat, a: S.Value, b: S.Value, p: Refines(a, b)
) -> Refines(S.right(op, S.Exact{}, x, a), S.right(op, S.Modulo{m}, x, b)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Bit{t}:
      Unit{}
    case S.Word{y}:
      %p : Refines(S.right(op, S.Exact{}, x, S.Word{y}), S.right(op, S.Modulo{m}, x, _))
      arithmetic(op, m, x, y)

def binary(
  op: S.Op, m: Nat, a: S.Value, b: S.Value, x: S.Value, y: S.Value,
  p: Refines(a, b), q: Refines(x, y)
) -> Refines(S.binary(op, S.Exact{}, a, x), S.binary(op, S.Modulo{m}, b, y)):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Bit{t}:
      %p : Refines(S.logic(op, t, x), S.binary(op, S.Modulo{m}, _, y))
      logic(op, t, x, y, q)
    case S.Word{n}:
      %p : Refines(S.right(op, S.Exact{}, n, x), S.binary(op, S.Modulo{m}, _, y))
      right(op, m, n, x, y, q)

# In the successful cases rewrite the machine environment at the newly
# bound symbol. The tail induction hypothesis then uses a common environment.
def bind(
  sym: Nat, env: G.Env, body: G.Expr, m: Nat,
  a: S.Value, b: S.Value, p: Refines(a, b),
  ih: Refines(G.eval(body, G.Bind{sym, a, env}, S.Exact{}),
              G.eval(body, G.Bind{sym, a, env}, S.Modulo{m}))
) -> Refines(S.seq(a, G.eval(body, G.Bind{sym, a, env}, S.Exact{})),
             S.seq(b, G.eval(body, G.Bind{sym, b, env}, S.Modulo{m}))):
  match a:
    case S.Fault{}:
      Unit{}
    case S.Word{w}:
      %p : Refines(G.eval(body, G.Bind{sym, S.Word{w}, env}, S.Exact{}), S.seq(_, G.eval(body, G.Bind{sym, _, env}, S.Modulo{m})))
      ih
    case S.Bit{t}:
      %p : Refines(G.eval(body, G.Bind{sym, S.Bit{t}, env}, S.Exact{}), S.seq(_, G.eval(body, G.Bind{sym, _, env}, S.Modulo{m})))
      ih

law simulation:
  for +e: G.Expr
  for +env: G.Env
  for +m: Nat
  Refines(G.eval(e, env, S.Exact{}), G.eval(e, env, S.Modulo{m}))

def simulation(e, env, m):
  match e:
    case G.Name{sym}:
      refl(G.lookup(env, sym))
    case G.Boolean{b}:
      {==}
    case G.Integer{n}:
      {==}
    case G.Length{x}:
      simulation(x, env, m)
    case G.CastU64{x}:
      simulation(x, env, m)
    case G.WrapU64{x}:
      simulation(x, env, m)
    case G.Not{x}:
      invert(G.eval(x, env, S.Exact{}), G.eval(x, env, S.Modulo{m}), simulation(x, env, m))
    case G.Binary{op, x, y}:
      binary(op, m,
             G.eval(x, env, S.Exact{}), G.eval(x, env, S.Modulo{m}),
             G.eval(y, env, S.Exact{}), G.eval(y, env, S.Modulo{m}),
             simulation(x, env, m), simulation(y, env, m))
    case G.If{c, y, n}:
      choose(G.eval(c, env, S.Exact{}), G.eval(c, env, S.Modulo{m}),
             G.eval(y, env, S.Exact{}), G.eval(y, env, S.Modulo{m}),
             G.eval(n, env, S.Exact{}), G.eval(n, env, S.Modulo{m}),
             simulation(c, env, m), simulation(y, env, m), simulation(n, env, m))
    case G.Let{sym, x, tail}:
      +v = G.eval(x, env, S.Exact{})
      bind(sym, env, tail, m, v, G.eval(x, env, S.Modulo{m}), simulation(x, env, m),
           simulation(tail, G.Bind{sym, v, env}, m))
    case G.Return{x}:
      simulation(x, env, m)
    case G.Block{x}:
      simulation(x, env, m)

def HasAnswer(x: Maybe<&2, Bool>) -> Type:
  match x:
    case None{}:
      Empty
    case Some{b}:
      Unit

def impossible(
  b: Bool, p: {None{} == Some{b} : Maybe<&2, Bool>}
) -> Empty:
  %Equal.sym(Maybe<&2, Bool>, None{}, Some{b}, p) : HasAnswer(_)
  Unit{}

def answer(
  x: S.Value, y: S.Value, b: Bool, h: Refines(x, y),
  p: {S.predicate(x) == Some{b} : Maybe<&2, Bool>}
) -> {S.predicate(y) == Some{b} : Maybe<&2, Bool>}:
  match x:
    case S.Fault{}:
      Empty.absurd({S.predicate(y) == Some{b} : Maybe<&2, Bool>}, impossible(b, p))
    case S.Word{w}:
      Empty.absurd({S.predicate(y) == Some{b} : Maybe<&2, Bool>}, impossible(b, p))
    case S.Bit{t}:
      %h : {S.predicate(_) == Some{b} : Maybe<&2, Bool>}
      p

def success(
  +e: G.Expr, +env: G.Env, +m: Nat, b: Bool,
  p: {S.predicate(G.eval(e, env, S.Exact{})) == Some{b} : Maybe<&2, Bool>}
) -> {S.predicate(G.eval(e, env, S.Modulo{m})) == Some{b} : Maybe<&2, Bool>}:
  answer(G.eval(e, env, S.Exact{}), G.eval(e, env, S.Modulo{m}), b, simulation(e, env, m), p)
