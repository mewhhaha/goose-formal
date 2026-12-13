import Base
import ./Semantics.bend as S

# The pre-optimization, symbol-resolved fragment of the Goose AST.
# Symbol numbers are unique across the captured call graph.
type Expr is Data:
  # Explicit failure of a checked sum or a caller obligation.
  Abort{}
  Name{symbol: Nat}
  Member{symbol: Nat, ordinal: Nat}
  Update{symbol: Nat, ordinal: Nat, value: Expr}
  Boolean{value: Bool}
  Constant{slot: Nat, value: Nat}
  NamedPower{slot: Nat, bits: Nat}
  Integer{value: Nat}
  Boundary{negative: Bool, bits: Nat}
  Power{bits: Nat}
  Length{slice: Expr}
  Index{slice: Expr, at: Expr}
  Column{table: Expr, address: Expr}
  Endpoint{left: Expr, right: Expr}
  Limit{view: Expr, sum: Expr}
  Slice{slice: Expr, bounds: Expr}
  # A zero-based i64 counter, bounded by a length and incremented by one.
  While{limit: Expr, data: Expr, op: S.Op, byte: Nat}
  Advance{record: Expr, amount: Expr}
  EmptyBytes{}
  Append{buffer: Expr, bytes: Expr}
  Push{buffer: Expr, byte: Expr}
  Unsigned{operand: Expr}
  Narrow{width: Nat, operand: Expr}
  CheckedNarrow{width: Nat, operand: Expr}
  Shr{operand: Expr, count: Expr}
  Pair{first: Expr, second: Expr}
  First{pair: Expr}
  Second{pair: Expr}
  From32{operand: Expr}
  From64{operand: Expr}
  To32{operand: Expr}
  To64{operand: Expr}
  WrapI8{operand: Expr}
  WrapI16{operand: Expr}
  Widen16{operand: Expr}
  Widen32{operand: Expr}
  Reinterpret{width: Nat, operand: Expr}
  Call{function: Nat, frame: Expr}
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
      S.choose(S.bit(Nat.is_eq(id, symbol)), v, lookup(prev, symbol))

# The only checked cast admitted here is from a slice length, which is
# nonnegative. Reinterpreting i64 bits as u64 also preserves the word.
def eval(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  match e:
    case Abort{}:
      S.Fault{}
    case Name{sym}:
      lookup(env, sym)
    case Update{sym, ordinal, x}:
      S.update(eval(x, env, policy), lookup(env, sym), ordinal)
    case Member{sym, ordinal}:
      S.member(lookup(env, sym), ordinal)
    case Boolean{b}:
      S.bit(b)
    case NamedPower{slot, bits}:
      S.power(bits)
    case Constant{slot, n}:
      S.word(n)
    case Boundary{sign, bits}:
      S.boundary(sign, bits)
    case Power{bits}:
      S.power(bits)
    case Integer{n}:
      S.word(n)
    case Length{xs}:
      S.length(eval(xs, env, policy))
    case Index{x, y}:
      S.apply(~S.index, eval(x, env, policy), eval(y, env, policy))
    case Column{x, y}:
      S.apply(~S.column, eval(x, env, policy), eval(y, env, policy))
    case Endpoint{x, y}:
      S.apply(~S.endpoint, eval(x, env, policy), eval(y, env, policy))
    case Limit{x, y}:
      S.apply(~S.capped, eval(x, env, policy), eval(y, env, policy))
    case Slice{x, y}:
      S.apply(~S.subview, eval(x, env, policy), eval(y, env, policy))
    case While{bound, data, op, byte}:
      S.scan(op, byte, eval(bound, env, policy), eval(data, env, policy))
    case EmptyBytes{}:
      S.buffer(Nil{})
    case Append{x, y}:
      S.apply(~S.splice, eval(x, env, policy), eval(y, env, policy))
    case Push{x, y}:
      S.apply(~S.push, eval(x, env, policy), eval(y, env, policy))
    case Unsigned{x}:
      S.unsigned(eval(x, env, policy))
    case CheckedNarrow{w, x}:
      S.apply(~S.checked_narrow, S.word(w), eval(x, env, policy))
    case Narrow{w, x}:
      S.apply(~S.narrow, S.word(w), eval(x, env, policy))
    case Shr{x, y}:
      S.apply(~S.shr, eval(x, env, policy), eval(y, env, policy))
    case Advance{x, y}:
      S.apply(~S.advance, eval(x, env, policy), eval(y, env, policy))
    case Pair{x, y}:
      S.apply(~S.pair, eval(x, env, policy), eval(y, env, policy))
    case First{p}:
      S.first(eval(p, env, policy))
    case Second{p}:
      S.second(eval(p, env, policy))
    case From32{x}:
      S.from32(eval(x, env, policy))
    case From64{x}:
      S.from64(eval(x, env, policy))
    case To32{x}:
      S.to32(eval(x, env, policy))
    case To64{x}:
      S.to64(eval(x, env, policy))
    case WrapI8{x}:
      S.wrap_i8(eval(x, env, policy))
    case WrapI16{x}:
      S.wrap_i16(eval(x, env, policy))
    case Widen16{x}:
      S.widen16(eval(x, env, policy))
    case Widen32{x}:
      S.widen32(eval(x, env, policy))
    case Reinterpret{width, x}:
      eval(x, env, policy)
    case Call{id, frame}:
      # Each direct call has a fresh frame of parameter lets followed
      # by the callee body. The caller environment is immutable.
      eval(frame, env, policy)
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
