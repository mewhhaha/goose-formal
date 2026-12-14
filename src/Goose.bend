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
  NamedLimit{slot: Nat, bits: Nat}
  NamedMagnitude{slot: Nat, groups: List<&2,Nat>}
  Magnitude{groups: List<&2,Nat>}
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
  SignedShr{operand: Expr, count: Expr}
  Loop{limit: Nat, out: Nat, state: Nat, body: Expr}
  Step{out: Nat, state: Nat, body: Expr, rest: Expr}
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
  Compute{op: S.Math, check: Bool, left: Expr, right: Expr}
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

# A step returns its answer on exit, a pair of new values on fall-through.
# Keep the next iteration separate so an evaluated step is only used once.
def copies(fuel: Nat, +out: Nat, +state: Nat, +body: Expr) -> Expr:
  match fuel:
    case 0n:
      Abort{}
    case 1n+n:
      Step{out,state,body,copies(n,out,state,body)}

# Expand bounded loops wherever a callee occurs. A loop inside an
# argument, condition or conversion has the same budget as a root loop.
# Exhaustion reaches Abort and must be excluded by the totality proof.
def prepare(e: Expr) -> Expr:
  match e:
    case Loop{limit, out, state, body}:
      copies(limit,out,state,prepare(body))
    case Update{symbol, ordinal, value}:
      Update{symbol, ordinal, prepare(value)}
    case Length{slice}:
      Length{prepare(slice)}
    case Index{slice, at}:
      Index{prepare(slice), prepare(at)}
    case Column{table, address}:
      Column{prepare(table), prepare(address)}
    case Endpoint{left, right}:
      Endpoint{prepare(left), prepare(right)}
    case Limit{view, sum}:
      Limit{prepare(view), prepare(sum)}
    case Slice{slice, bounds}:
      Slice{prepare(slice), prepare(bounds)}
    case While{limit, data, op, byte}:
      While{prepare(limit), prepare(data), op, byte}
    case Advance{record, amount}:
      Advance{prepare(record), prepare(amount)}
    case Append{buffer, bytes}:
      Append{prepare(buffer), prepare(bytes)}
    case Push{buffer, byte}:
      Push{prepare(buffer), prepare(byte)}
    case Unsigned{operand}:
      Unsigned{prepare(operand)}
    case Narrow{width, operand}:
      Narrow{width, prepare(operand)}
    case CheckedNarrow{width, operand}:
      CheckedNarrow{width, prepare(operand)}
    case Shr{operand, count}:
      Shr{prepare(operand), prepare(count)}
    case SignedShr{operand, count}:
      SignedShr{prepare(operand), prepare(count)}
    case Step{out, state, body, rest}:
      Step{out, state, prepare(body), prepare(rest)}
    case Pair{first, second}:
      Pair{prepare(first), prepare(second)}
    case First{pair}:
      First{prepare(pair)}
    case Second{pair}:
      Second{prepare(pair)}
    case From32{operand}:
      From32{prepare(operand)}
    case From64{operand}:
      From64{prepare(operand)}
    case To32{operand}:
      To32{prepare(operand)}
    case To64{operand}:
      To64{prepare(operand)}
    case WrapI8{operand}:
      WrapI8{prepare(operand)}
    case WrapI16{operand}:
      WrapI16{prepare(operand)}
    case Widen16{operand}:
      Widen16{prepare(operand)}
    case Widen32{operand}:
      Widen32{prepare(operand)}
    case Reinterpret{width, operand}:
      Reinterpret{width, prepare(operand)}
    case Call{function, frame}:
      Call{function, prepare(frame)}
    case CastU64{operand}:
      CastU64{prepare(operand)}
    case WrapU64{operand}:
      WrapU64{prepare(operand)}
    case Not{operand}:
      Not{prepare(operand)}
    case Compute{op, check, left, right}:
      Compute{op, check, prepare(left), prepare(right)}
    case Binary{op, left, right}:
      Binary{op, prepare(left), prepare(right)}
    case If{condition, yes, no}:
      If{prepare(condition), prepare(yes), prepare(no)}
    case Let{symbol, initial, rest}:
      Let{symbol, prepare(initial), prepare(rest)}
    case Return{result}:
      Return{prepare(result)}
    case Block{body}:
      Block{prepare(body)}
    case other:
      other

# A direct call can rebind its first argument. This only chooses
# which of two equivalent strict bindings to use (see Refine.strict_let).
def replaces(sym: Nat, rhs: Expr) -> Bool:
  match rhs:
    case Call{id, Let{slot, Name{prior}, body}}:
      Nat.is_eq(sym,prior)
    case _:
      False{}

def execute(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  match e:
    case Step{out, state, body, rest}:
      S.resume(execute(body,env,policy),
        +a => +b => execute(rest,Bind{state,b,Bind{out,a,env}},policy))
    case Loop{limit, out, state, body}:
      S.Fault{}
    case Abort{}:
      S.Fault{}
    case Name{sym}:
      lookup(env, sym)
    case Update{sym, ordinal, x}:
      S.update(execute(x, env, policy), lookup(env, sym), ordinal)
    case Member{sym, ordinal}:
      S.member(lookup(env, sym), ordinal)
    case Boolean{b}:
      S.bit(b)
    case Magnitude{groups}:
      S.magnitude(groups)
    case NamedMagnitude{slot,groups}:
      S.magnitude(groups)
    case NamedLimit{slot,bits}:
      S.boundary(False{},bits)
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
      S.length(execute(xs, env, policy))
    case Index{x, y}:
      S.apply(~S.index, execute(x, env, policy), execute(y, env, policy))
    case Column{x, y}:
      S.apply(~S.column, execute(x, env, policy), execute(y, env, policy))
    case Endpoint{x, y}:
      S.apply(~S.endpoint, execute(x, env, policy), execute(y, env, policy))
    case Limit{x, y}:
      S.apply(~S.capped, execute(x, env, policy), execute(y, env, policy))
    case Slice{x, y}:
      S.apply(~S.subview, execute(x, env, policy), execute(y, env, policy))
    case While{bound, data, op, byte}:
      S.scan(op, byte, execute(bound, env, policy), execute(data, env, policy))
    case EmptyBytes{}:
      S.buffer(Nil{})
    case Append{x, y}:
      S.apply(~S.splice, execute(x, env, policy), execute(y, env, policy))
    case Push{x, y}:
      S.apply(~S.push, execute(x, env, policy), execute(y, env, policy))
    case Unsigned{x}:
      S.unsigned(execute(x, env, policy))
    case CheckedNarrow{w, x}:
      S.apply(~S.checked_narrow, S.word(w), execute(x, env, policy))
    case Narrow{w, x}:
      S.apply(~S.narrow, S.word(w), execute(x, env, policy))
    case SignedShr{x, y}:
      S.apply(~S.shr_signed, execute(x, env, policy), execute(y, env, policy))
    case Shr{x, y}:
      S.apply(~S.shr, execute(x, env, policy), execute(y, env, policy))
    case Advance{x, y}:
      S.apply(~S.advance, execute(x, env, policy), execute(y, env, policy))
    case Pair{x, y}:
      S.apply(~S.pair, execute(x, env, policy), execute(y, env, policy))
    case First{p}:
      S.first(execute(p, env, policy))
    case Second{p}:
      S.second(execute(p, env, policy))
    case From32{x}:
      S.from32(execute(x, env, policy))
    case From64{x}:
      S.from64(execute(x, env, policy))
    case To32{x}:
      S.to32(execute(x, env, policy))
    case To64{x}:
      S.to64(execute(x, env, policy))
    case WrapI8{x}:
      S.wrap_i8(execute(x, env, policy))
    case WrapI16{x}:
      S.wrap_i16(execute(x, env, policy))
    case Widen16{x}:
      S.widen16(execute(x, env, policy))
    case Widen32{x}:
      S.widen32(execute(x, env, policy))
    case Reinterpret{width, x}:
      execute(x, env, policy)
    case Call{id, frame}:
      # Each direct call has a fresh frame of parameter lets followed
      # by the callee body. The caller environment is immutable.
      execute(frame, env, policy)
    case CastU64{x}:
      execute(x, env, policy)
    case WrapU64{x}:
      execute(x, env, policy)
    case Not{x}:
      S.invert(execute(x, env, policy))
    case Compute{op, check, x, y}:
      S.calculate(op, check, policy, execute(x, env, policy), execute(y, env, policy))
    case Binary{op, x, y}:
      S.binary(op, policy, execute(x, env, policy), execute(y, env, policy))
    case If{c, y, n}:
      S.choose(execute(c, env, policy), execute(y, env, policy), execute(n, env, policy))
    case Let{+sym, +x, rest}:
      S.stage(replaces(sym,x), execute(x,env,policy),
        +v => execute(rest,Bind{sym,v,env},policy))
    case Return{x}:
      execute(x, env, policy)
    case Block{x}:
      execute(x, env, policy)

def eval(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  execute(prepare(e),env,policy)
