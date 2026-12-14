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
  Literal32{groups: List<&2,Nat>}
  WidenUnsigned{source: Nat, target: Nat, operand: Expr}
  Magnitude{groups: List<&2,Nat>}
  Integer{value: Nat}
  Boundary{negative: Bool, bits: Nat}
  Power{bits: Nat}
  Length{slice: Expr}
  Index{slice: Expr, at: Expr}
  Column{table: Expr, address: Expr}
  Earlier{record: Nat, field: Nat, key: Nat, narrow: Bool}
  Search{record: Nat, field: Nat, key: Nat, narrow: Bool, column: Nat, small: Bool, wanted: Nat, start: Expr}
  Chain{record: Nat, field: Nat, key: Nat, narrow: Bool, gate: S.Gate, start: Expr}
  Walk{record: Nat, field: Nat, slot: Nat, test: Expr, stop: Expr, found: Expr, step: Expr, finish: Expr}
  Endpoint{left: Expr, right: Expr}
  Limit{view: Expr, sum: Expr}
  Slice{slice: Expr, bounds: Expr}
  # A zero-based i64 counter, bounded by a length and incremented by one.
  While{limit: Expr, data: Expr, op: S.Op, byte: Nat}
  Advance{record: Expr, amount: Expr}
  EmptyBytes{}
  EmptyView{}
  Append{buffer: Expr, bytes: Expr}
  Push{buffer: Expr, byte: Expr}
  Unsigned{operand: Expr}
  Narrow{width: Nat, operand: Expr}
  CheckedNarrow{width: Nat, operand: Expr}
  Shr{operand: Expr, count: Expr}
  SignedShr{operand: Expr, count: Expr}
  Loop{limit: Nat, out: Nat, state: Nat, body: Expr}
  # Iterate over a slice parameter. A fall-through step supplies the
  # next accumulator and index. Other results leave the function.
  Each{source: Nat, item: Nat, index: Nat, acc: Nat, body: Expr, finish: Expr}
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
  CheckedSigned{positive_bits: Nat, operand: Expr}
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
def copies(fuel: Nat, +out: Nat, +state: Nat, +body: Expr, finish: Expr) -> Expr:
  match fuel:
    case 0n:
      finish
    case 1n+n:
      Step{out,state,body,copies(n,out,state,body,finish)}

# Use the actual parameter length, including zero. The guard checks
# that the region at the loop site still has the same length. Each
# element read has its own bounds check in execute.
def iteration(input: S.Value, +src: Nat, item: Nat, +index: Nat, acc: Nat,
              body: Expr, finish: Expr) -> Expr:
  match input:
    case S.Good{S.View{off,+n,data}}:
      step : Expr = Let{item,Index{Name{src},Name{index}},body}
      If{Binary{S.Eq{},Length{Name{src}},Integer{n}},
         Let{index,Integer{0n},copies(n,acc,index,step,finish)},Abort{}}
    case _:
      Abort{}

# A while loop carries one local. Evaluate the test at the top,
# take a possible early return, then bind the next value exactly once.
def walk(fuel: Nat, +slot: Nat, +test: Expr, +stop: Expr, +found: Expr, +step: Expr, +finish: Expr) -> Expr:
  match fuel:
    case 0n:
      Abort{}
    case 1n+n:
      If{test,If{stop,found,Let{slot,step,walk(n,slot,test,stop,found,step,finish)}},finish}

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
    case Search{record, field, key, narrow, column, small, wanted, start}:
      S.search(execute(start,env,policy),lookup(env,wanted),S.member(lookup(env,record),field),
        key,narrow,column,small)
    case Chain{record, field, key, narrow, gate, start}:
      S.check_path(execute(start,env,policy),S.member(lookup(env,record),field),key,narrow,gate)
    case Earlier{record, field, key, narrow}:
      S.earlier(S.member(lookup(env,record),field),key,narrow)
    case Walk{record, field, slot, test, stop, found, step, finish}:
      S.Fault{}
    case Step{out, state, body, rest}:
      S.resume(execute(body,env,policy),
        +a => +b => execute(rest,Bind{state,b,Bind{out,a,env}},policy))
    case Loop{limit, out, state, body}:
      S.Fault{}
    case Each{src, item, index, acc, body, finish}:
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
    case Literal32{groups}:
      S.literal32(groups)
    case WidenUnsigned{source, target, operand}:
      S.widen_unsigned(execute(operand,env,policy))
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
    case EmptyView{}:
      S.view(Nil{})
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
    case CheckedSigned{k, x}:
      S.checked_signed(policy,k,execute(x,env,policy))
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

# Keep a single occurrence of the incoming scope in the recursive
# traversal. The exact value supplies the budget of a later loop.
def extend_scope(symbol: Nat, value: Expr, +env: Env) -> Env:
  Bind{symbol,execute(value,env,S.Exact{}),env}

# Expand bounded loops wherever a callee occurs. A loop inside an
# argument, condition or conversion has the same budget as a root loop.
# Exhaustion reaches Abort and must be excluded by the totality proof.
def expand(e: Expr, +env: Env) -> Expr:
  match e:
    case Search{record, field, key, narrow, column, small, wanted, start}:
      Search{record,field,key,narrow,column,small,wanted,expand(start,env)}
    case Chain{record, field, key, narrow, gate, start}:
      Chain{record,field,key,narrow,gate,expand(start,env)}
    case Walk{record, field, slot, test, stop, found, step, finish}:
      fuel = S.visits(S.member(lookup(env,record),field))
      walk(fuel,slot,expand(test,env),expand(stop,env),expand(found,env),expand(step,env),expand(finish,env))
    case Loop{limit, out, state, body}:
      copies(limit,out,state,expand(body,env),Abort{})
    case Each{+src, item, index, acc, body, finish}:
      iteration(lookup(env,src),src,item,index,acc,expand(body,env),expand(finish,env))
    case Update{symbol, ordinal, value}:
      Update{symbol, ordinal, expand(value,env)}
    case Length{slice}:
      Length{expand(slice,env)}
    case Index{slice, at}:
      Index{expand(slice,env), expand(at,env)}
    case Column{table, address}:
      Column{expand(table,env), expand(address,env)}
    case Endpoint{left, right}:
      Endpoint{expand(left,env), expand(right,env)}
    case Limit{view, sum}:
      Limit{expand(view,env), expand(sum,env)}
    case Slice{slice, bounds}:
      Slice{expand(slice,env), expand(bounds,env)}
    case While{limit, data, op, byte}:
      While{expand(limit,env), expand(data,env), op, byte}
    case Advance{record, amount}:
      Advance{expand(record,env), expand(amount,env)}
    case Append{buffer, bytes}:
      Append{expand(buffer,env), expand(bytes,env)}
    case Push{buffer, byte}:
      Push{expand(buffer,env), expand(byte,env)}
    case Unsigned{operand}:
      Unsigned{expand(operand,env)}
    case Narrow{width, operand}:
      Narrow{width, expand(operand,env)}
    case CheckedNarrow{width, operand}:
      CheckedNarrow{width, expand(operand,env)}
    case Shr{operand, count}:
      Shr{expand(operand,env), expand(count,env)}
    case SignedShr{operand, count}:
      SignedShr{expand(operand,env), expand(count,env)}
    case Step{out, state, body, rest}:
      Step{out, state, expand(body,env), expand(rest,env)}
    case Pair{first, second}:
      Pair{expand(first,env), expand(second,env)}
    case First{pair}:
      First{expand(pair,env)}
    case Second{pair}:
      Second{expand(pair,env)}
    case From32{operand}:
      From32{expand(operand,env)}
    case From64{operand}:
      From64{expand(operand,env)}
    case To32{operand}:
      To32{expand(operand,env)}
    case To64{operand}:
      To64{expand(operand,env)}
    case WrapI8{operand}:
      WrapI8{expand(operand,env)}
    case WrapI16{operand}:
      WrapI16{expand(operand,env)}
    case Widen16{operand}:
      Widen16{expand(operand,env)}
    case Widen32{operand}:
      Widen32{expand(operand,env)}
    case WidenUnsigned{source, target, operand}:
      WidenUnsigned{source,target,expand(operand,env)}
    case CheckedSigned{k, operand}:
      CheckedSigned{k,expand(operand,env)}
    case Reinterpret{width, operand}:
      Reinterpret{width, expand(operand,env)}
    case Call{function, frame}:
      Call{function, expand(frame,env)}
    case CastU64{operand}:
      CastU64{expand(operand,env)}
    case WrapU64{operand}:
      WrapU64{expand(operand,env)}
    case Not{operand}:
      Not{expand(operand,env)}
    case Compute{op, check, left, right}:
      Compute{op, check, expand(left,env), expand(right,env)}
    case Binary{op, left, right}:
      Binary{op, expand(left,env), expand(right,env)}
    case If{condition, yes, no}:
      If{expand(condition,env), expand(yes,env), expand(no,env)}
    case Let{+symbol, initial, rest}:
      # Size loops in the scope of their actual arguments. In particular
      # the extent of a borrowed subslice need not equal any root input.
      # Only the unrolling budget comes from this exact evaluation.
      # execute still evaluates every binding under its own policy.
      +value = expand(initial,env)
      scope = extend_scope(symbol,value,env)
      Let{symbol,value,expand(rest,scope)}
    case Return{result}:
      Return{expand(result,env)}
    case Block{body}:
      Block{expand(body,env)}
    case other:
      other

# Only Walk, Loop and Each need syntactic unrolling. A bounded scan
# (While) is already a primitive of execute. Inspect children including
# call frames, where an iteration can use a caller's borrowed slice.
# For ordinary expression trees, skip the construction of environments
# and execute the original syntax directly.
def needs_expansion(e: Expr) -> Bool:
  match e:
    case Search{record, field, key, narrow, column, small, wanted, start}:
      needs_expansion(start)
    case Chain{record, field, key, narrow, gate, start}:
      needs_expansion(start)
    case Walk{record, field, slot, test, stop, found, step, finish}:
      True{}
    case Loop{limit, out, state, body}:
      True{}
    case Each{src, item, index, acc, body, finish}:
      True{}
    case Update{symbol, ordinal, value}:
      needs_expansion(value)
    case Length{slice}:
      needs_expansion(slice)
    case Index{slice, at}:
      Bool.or(needs_expansion(slice),needs_expansion(at))
    case Column{table, address}:
      Bool.or(needs_expansion(table),needs_expansion(address))
    case Endpoint{left, right}:
      Bool.or(needs_expansion(left),needs_expansion(right))
    case Limit{view, sum}:
      Bool.or(needs_expansion(view),needs_expansion(sum))
    case Slice{slice, bounds}:
      Bool.or(needs_expansion(slice),needs_expansion(bounds))
    case While{limit, data, op, byte}:
      Bool.or(needs_expansion(limit),needs_expansion(data))
    case Advance{record, amount}:
      Bool.or(needs_expansion(record),needs_expansion(amount))
    case Append{buffer, bytes}:
      Bool.or(needs_expansion(buffer),needs_expansion(bytes))
    case Push{buffer, byte}:
      Bool.or(needs_expansion(buffer),needs_expansion(byte))
    case Unsigned{operand}:
      needs_expansion(operand)
    case Narrow{width, operand}:
      needs_expansion(operand)
    case CheckedNarrow{width, operand}:
      needs_expansion(operand)
    case Shr{operand, count}:
      Bool.or(needs_expansion(operand),needs_expansion(count))
    case SignedShr{operand, count}:
      Bool.or(needs_expansion(operand),needs_expansion(count))
    case Step{out, state, body, rest}:
      Bool.or(needs_expansion(body),needs_expansion(rest))
    case Pair{first, second}:
      Bool.or(needs_expansion(first),needs_expansion(second))
    case First{pair}:
      needs_expansion(pair)
    case Second{pair}:
      needs_expansion(pair)
    case From32{operand}:
      needs_expansion(operand)
    case From64{operand}:
      needs_expansion(operand)
    case To32{operand}:
      needs_expansion(operand)
    case To64{operand}:
      needs_expansion(operand)
    case WrapI8{operand}:
      needs_expansion(operand)
    case WrapI16{operand}:
      needs_expansion(operand)
    case Widen16{operand}:
      needs_expansion(operand)
    case Widen32{operand}:
      needs_expansion(operand)
    case WidenUnsigned{source, target, operand}:
      needs_expansion(operand)
    case CheckedSigned{k, operand}:
      needs_expansion(operand)
    case Reinterpret{width, operand}:
      needs_expansion(operand)
    case Call{function, frame}:
      needs_expansion(frame)
    case CastU64{operand}:
      needs_expansion(operand)
    case WrapU64{operand}:
      needs_expansion(operand)
    case Not{operand}:
      needs_expansion(operand)
    case Compute{op, check, left, right}:
      Bool.or(needs_expansion(left),needs_expansion(right))
    case Binary{op, left, right}:
      Bool.or(needs_expansion(left),needs_expansion(right))
    case If{condition, yes, no}:
      Bool.or(needs_expansion(condition),Bool.or(needs_expansion(yes),needs_expansion(no)))
    case Let{symbol, initial, rest}:
      Bool.or(needs_expansion(initial),needs_expansion(rest))
    case Return{result}:
      needs_expansion(result)
    case Block{body}:
      needs_expansion(body)
    case other:
      False{}

def prepare(+e: Expr, env: Env) -> Expr:
  Bool.pick(Expr,needs_expansion(e),expand(e,env),e)

def eval(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  execute(prepare(e,env),env,policy)
