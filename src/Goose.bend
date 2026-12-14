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

# Expand bounded loops wherever a callee occurs. A loop inside an
# argument, condition or conversion has the same budget as a root loop.
# Exhaustion reaches Abort and must be excluded by the totality proof.
def prepare(+env: Env, e: Expr) -> Expr:
  match e:
    case Search{record, field, key, narrow, column, small, wanted, start}:
      Search{record,field,key,narrow,column,small,wanted,prepare(env,start)}
    case Chain{record, field, key, narrow, gate, start}:
      Chain{record,field,key,narrow,gate,prepare(env,start)}
    case Walk{record, field, slot, test, stop, found, step, finish}:
      fuel = S.visits(S.member(lookup(env,record),field))
      walk(fuel,slot,prepare(env,test),prepare(env,stop),prepare(env,found),prepare(env,step),prepare(env,finish))
    case Loop{limit, out, state, body}:
      copies(limit,out,state,prepare(env,body),Abort{})
    case Each{+src, item, index, acc, body, finish}:
      iteration(lookup(env,src),src,item,index,acc,prepare(env,body),prepare(env,finish))
    case Update{symbol, ordinal, value}:
      Update{symbol, ordinal, prepare(env,value)}
    case Length{slice}:
      Length{prepare(env,slice)}
    case Index{slice, at}:
      Index{prepare(env,slice), prepare(env,at)}
    case Column{table, address}:
      Column{prepare(env,table), prepare(env,address)}
    case Endpoint{left, right}:
      Endpoint{prepare(env,left), prepare(env,right)}
    case Limit{view, sum}:
      Limit{prepare(env,view), prepare(env,sum)}
    case Slice{slice, bounds}:
      Slice{prepare(env,slice), prepare(env,bounds)}
    case While{limit, data, op, byte}:
      While{prepare(env,limit), prepare(env,data), op, byte}
    case Advance{record, amount}:
      Advance{prepare(env,record), prepare(env,amount)}
    case Append{buffer, bytes}:
      Append{prepare(env,buffer), prepare(env,bytes)}
    case Push{buffer, byte}:
      Push{prepare(env,buffer), prepare(env,byte)}
    case Unsigned{operand}:
      Unsigned{prepare(env,operand)}
    case Narrow{width, operand}:
      Narrow{width, prepare(env,operand)}
    case CheckedNarrow{width, operand}:
      CheckedNarrow{width, prepare(env,operand)}
    case Shr{operand, count}:
      Shr{prepare(env,operand), prepare(env,count)}
    case SignedShr{operand, count}:
      SignedShr{prepare(env,operand), prepare(env,count)}
    case Step{out, state, body, rest}:
      Step{out, state, prepare(env,body), prepare(env,rest)}
    case Pair{first, second}:
      Pair{prepare(env,first), prepare(env,second)}
    case First{pair}:
      First{prepare(env,pair)}
    case Second{pair}:
      Second{prepare(env,pair)}
    case From32{operand}:
      From32{prepare(env,operand)}
    case From64{operand}:
      From64{prepare(env,operand)}
    case To32{operand}:
      To32{prepare(env,operand)}
    case To64{operand}:
      To64{prepare(env,operand)}
    case WrapI8{operand}:
      WrapI8{prepare(env,operand)}
    case WrapI16{operand}:
      WrapI16{prepare(env,operand)}
    case Widen16{operand}:
      Widen16{prepare(env,operand)}
    case Widen32{operand}:
      Widen32{prepare(env,operand)}
    case WidenUnsigned{source, target, operand}:
      WidenUnsigned{source,target,prepare(env,operand)}
    case CheckedSigned{k, operand}:
      CheckedSigned{k,prepare(env,operand)}
    case Reinterpret{width, operand}:
      Reinterpret{width, prepare(env,operand)}
    case Call{function, frame}:
      Call{function, prepare(env,frame)}
    case CastU64{operand}:
      CastU64{prepare(env,operand)}
    case WrapU64{operand}:
      WrapU64{prepare(env,operand)}
    case Not{operand}:
      Not{prepare(env,operand)}
    case Compute{op, check, left, right}:
      Compute{op, check, prepare(env,left), prepare(env,right)}
    case Binary{op, left, right}:
      Binary{op, prepare(env,left), prepare(env,right)}
    case If{condition, yes, no}:
      If{prepare(env,condition), prepare(env,yes), prepare(env,no)}
    case Let{symbol, initial, rest}:
      Let{symbol, prepare(env,initial), prepare(env,rest)}
    case Return{result}:
      Return{prepare(env,result)}
    case Block{body}:
      Block{prepare(env,body)}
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

def eval(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  execute(prepare(env,e),env,policy)
