import Base
import ./Semantics.bend as S

# The pre-optimization, symbol-resolved fragment of the Goose AST.
# Symbol numbers are unique within the selected function.
type Expr is Data:
  Name{symbol: Nat}
  Boolean{value: Bool}
  Integer{value: Nat}
  Length{slice: Expr}
  CastU64{operand: Expr}
  WrapU64{operand: Expr}
  Not{operand: Expr}
  Binary{op: S.Op, left: Expr, right: Expr}
  If{condition: Expr, yes: Expr, no: Expr}
  Let{symbol: Nat, initial: Expr, rest: Expr}
  Return{result: Expr}
  Block{body: Expr}

type Env is Data:
  EmptyEnv{}
  Bind{symbol: Nat, value: S.Value, previous: Env}

def lookup(env: Env, +symbol: Nat) -> S.Value:
  match env:
    case EmptyEnv{}:
      S.Fault{}
    case Bind{id, v, prev}:
      S.choose(S.Bit{Nat.is_eq(id, symbol)}, v, lookup(prev, symbol))

# The only checked cast admitted here is from a slice length, which is
# nonnegative. Reinterpreting i64 bits as u64 also preserves the word.
def eval(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  match e:
    case Name{sym}:
      lookup(env, sym)
    case Boolean{b}:
      S.Bit{b}
    case Integer{n}:
      S.Word{n}
    case Length{xs}:
      eval(xs, env, policy)
    case CastU64{x}:
      eval(x, env, policy)
    case WrapU64{x}:
      eval(x, env, policy)
    case Not{x}:
      S.invert(eval(x, env, policy))
    case Binary{op, x, y}:
      S.binary(op, policy, eval(x, env, policy), eval(y, env, policy))
    case If{c, y, n}:
      S.choose(eval(c, env, policy), eval(y, env, policy), eval(n, env, policy))
    case Let{sym, x, rest}:
      +v = eval(x, env, policy)
      S.seq(v, eval(rest, Bind{sym, v, env}, policy))
    case Return{x}:
      eval(x, env, policy)
    case Block{x}:
      eval(x, env, policy)
