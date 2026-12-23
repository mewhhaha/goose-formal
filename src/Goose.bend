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
  OpenTable{record: Nat, field: Nat, target: Nat, other: Nat}
  Earlier{record: Nat, field: Nat, key: Nat, narrow: Bool}
  RowsWithin{record: Nat, field: Nat, key: Nat, narrow: Bool, target: Nat, other: Nat}
  Bitmap{record: Nat, data: Nat, summary: Nat, after: Nat}
  ValidViews{record: Nat, field: Nat, lo: Nat, hi: Nat, bytes: Nat}
  Reaches{record: Nat, field: Nat, routes: List<&2,S.Route>, last: Nat, start: Nat, depth: Maybe<&2,Nat>}
  Ends{record: Nat, field: Nat, routes: List<&2,S.Route>, start: Nat}
  RankedLayout{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout}
  RankedRegion{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, memo: S.WidthMemo}
  RankedClone{record: Nat, types: Nat, nodes: Nat, key: Nat, depth: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, owner: Nat, growing: Nat}
  RankedStorage{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, fixed: Nat}
  RankedImage{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays}
  SearchVia{record: Nat, field: Nat, key: Nat, narrow: Bool, target: Nat, other: Nat, column: Nat, small: Bool, wanted: Nat, start: Expr}
  Search{record: Nat, field: Nat, key: Nat, narrow: Bool, column: Nat, small: Bool, wanted: Nat, start: Expr}
  LinkedRows{record: Nat, field: Nat, key: Nat, narrow: Bool, column: Nat, small: Bool, target: Nat, other: Nat, start: Expr}
  GuardedRows{record: Nat, field: Nat, key: Nat, narrow: Bool, column: Nat, small: Bool, target: Nat, other: Nat, test: S.CheckChild, start: Expr}
  Chain{record: Nat, field: Nat, key: Nat, narrow: Bool, gate: S.Gate, start: Expr}
  Follow{record: Nat, field: Nat, key: Nat, narrow: Bool, gate: S.Gate, start: Expr}
  Walk{record: Nat, field: Nat, slot: Nat, test: Expr, stop: Expr, found: Expr, step: Expr, finish: Expr}
  Span{source: Nat, slot: Nat, stop: Expr, found: Expr, finish: Expr}
  # A loop over a byte slice that can update several locals. Its body
  # continues through Recur after rebinding them, or leaves the function.
  Across{source: Nat, body: Expr}
  Endpoint{left: Expr, right: Expr}
  Limit{view: Expr, sum: Expr}
  Slice{slice: Expr, bounds: Expr}
  # A zero-based i64 counter, bounded by a length and incremented by one.
  While{limit: Expr, data: Expr, op: S.Op, byte: Nat}
  Advance{record: Expr, amount: Expr}
  EmptyBytes{}
  EmptyView{}
  Literal{bytes: List<&2,Nat>}
  Append{buffer: Expr, bytes: Expr}
  EmptyRow{}
  MaskWord{width: Nat}
  RowCell{value: Expr, rest: Expr}
  PushRow{table: Expr, row: Expr}
  Revise{table: Expr, change: Expr}
  Resize{table: Expr, change: Expr}
  # Whether a list threaded through a table has a row with given columns.
  Linked{table: Expr, probe: Expr}
  Push{buffer: Expr, byte: Expr}
  StoreByte{buffer: Expr, change: Expr}
  Unsigned{operand: Expr}
  Narrow{width: Nat, operand: Expr}
  CheckedNarrow{width: Nat, operand: Expr}
  Shr{operand: Expr, count: Expr}
  SignedShr{operand: Expr, count: Expr}
  Loop{limit: Nat, out: Nat, state: Nat, body: Expr}
  RankedTree{record: Nat, keys: Nat, links: Nat, body: Expr}
  DepthTree{record: Nat, keys: Nat, links: Nat, body: Expr}
  Expanded{body: Expr}
  Ranked{record: Nat, keys: Nat, links: Nat, body: Expr}
  Limited{last: Nat, depth: Nat, body: Expr}
  LimitedRows{record: Nat, table: Nat, body: Expr}
  Recur{}
  ShortFold{owner: Nat, cursor: Nat, acc: Nat, tmp: Nat, gate: Expr, step: Expr}
  Fold{owner: Nat, cursor: Nat, acc: Nat, tmp: Nat, gate: Expr, step: Expr}
  ScratchByte{byte: Nat, padding: Nat}
  CursorPrefix{result: Nat}
  ZeroBytes{count: Nat}
  CursorSuffix{data: Nat, start: Nat}
  SignedText{value: Nat}
  SliceGroups{signed: Bool, dest: Nat, offset: Nat, input: Nat}
  GrowScalar{array: Nat, target: Nat}
  GrowRecord{array: Nat, target: Nat, bytes: List<&2,Nat>}
  # Iterate over a slice parameter. A fall-through step supplies the
  # next accumulator and index. Other results leave the function.
  Each{source: Nat, item: Nat, index: Nat, acc: Nat, body: Expr, finish: Expr}
  Step{out: Nat, state: Nat, body: Expr, rest: Expr}
  Pair{first: Expr, second: Expr}
  First{pair: Expr}
  Second{pair: Expr}
  # Close a written buffer, so that a later length sees all of it.
  Settle{buffer: Expr}
  From32{operand: Expr}
  Ctz64{operand: Expr}
  From64{operand: Expr}
  To32{operand: Expr}
  To64{operand: Expr}
  Demote{operand: Expr}
  Promote{operand: Expr}
  Ordered{operand: Expr}
  WrapI8{operand: Expr}
  WrapI16{operand: Expr}
  Widen16{operand: Expr}
  Cast32{operand: Expr}
  Widen32{operand: Expr}
  CheckedSigned{positive_bits: Nat, operand: Expr}
  Reinterpret{width: Nat, operand: Expr}
  Call{function: Nat, frame: Expr}
  CastU64{operand: Expr}
  WrapU64{operand: Expr}
  Not{operand: Expr}
  Compute32{op: S.Math, left: Expr, right: Expr}
  Compute{op: S.Math, check: Bool, left: Expr, right: Expr}
  Binary{op: S.Op, left: Expr, right: Expr}
  If{condition: Expr, yes: Expr, no: Expr}
  Let{symbol: Nat, initial: Expr, rest: Expr}
  Return{result: Expr}
  Block{body: Expr}
  Share{value: Expr}

type Env is Data:
  EmptyEnv{}
  Bind{symbol: Nat, value: S.Value, previous: Env}

def lookup(env: Env, +symbol: Nat) -> S.Value:
  match env:
    case EmptyEnv{}:
      S.Fault{}
    case Bind{id, v, prev}:
      S.choose(S.bit(Nat.is_eq(id, symbol)), v, lookup(prev, symbol))

# A query without a depth of its own enters its callee at depth zero.
def level(env: Env, depth: Maybe<&2,Nat>) -> S.Value:
  match depth:
    case None{}: S.word(0n)
    case Some{slot}: lookup(env, slot)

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

# A continuing step returns ((accumulator, receiver), next). Bind the
# step once, replace all three inputs, and retest the signed cursor.
# Use one final test after the last possible row. Exhaustion is a fault.
def fold(fuel: Nat, +owner: Nat, +cursor: Nat, +acc: Nat, +tmp: Nat,
         +gate: Expr, +step: Expr) -> Expr:
  match fuel:
    case 0n:
      Abort{}
    case 1n+n:
      If{gate,Let{tmp,step,
        Let{cursor,Second{Name{tmp}},
        Let{acc,First{First{Name{tmp}}},
        Let{owner,Second{First{Name{tmp}}},fold(n,owner,cursor,acc,tmp,gate,step)}}}},
        Pair{Name{acc},Name{owner}}}

# A search breaks on the first true result. Return the exact receiver
# of that child without charging another visit or loading a successor.
def short_fold(fuel: Nat, +owner: Nat, +cursor: Nat, +acc: Nat, +tmp: Nat,
         +gate: Expr, +step: Expr) -> Expr:
  match fuel:
    case 0n:
      Abort{}
    case 1n+n:
      If{gate,Let{tmp,step,
        Let{cursor,Second{Name{tmp}},
        Let{acc,First{First{Name{tmp}}},
        Let{owner,Second{First{Name{tmp}}},
          If{Name{acc},Pair{Name{acc},Name{owner}},short_fold(n,owner,cursor,acc,tmp,gate,step)}}}}},
        Pair{Name{acc},Name{owner}}}

# Keep the actual call frame and arguments. Only recursive edges in the
# current body use the preceding approximation. A nested Ranked query
# owns its own edges. An unexpanded marker cannot execute.
def plug(e: Expr, +links: Nat, +child: Expr) -> Expr:
  match e:
    case Recur{}:
      child
    case ShortFold{owner,cursor,acc,tmp,gate,step}:
      short_fold(links,owner,cursor,acc,tmp,gate,plug(step,links,child))
    case Fold{owner,cursor,acc,tmp,gate,step}:
      fold(links,owner,cursor,acc,tmp,gate,plug(step,links,child))
    case Walk{record,field,cursor,test,stop,found,step,finish}:
      walk(links,cursor,plug(test,links,child),plug(stop,links,child),
        plug(found,links,child),plug(step,links,child),plug(finish,links,child))
    case Return{result}:
      Return{plug(result,links,child)}
    case Binary{op,x,y}:
      Binary{op,plug(x,links,child),plug(y,links,child)}
    case Not{test}:
      Not{plug(test,links,child)}
    case Let{slot,x,y}:
      Let{slot,plug(x,links,child),plug(y,links,child)}
    case If{test,yes,no}:
      If{test,plug(yes,links,child),plug(no,links,child)}
    case Pair{x,y}:
      Pair{plug(x,links,child),plug(y,links,child)}
    case Block{body}:
      Block{plug(body,links,child)}
    case Share{value}:
      Share{plug(value,links,child)}
    case Call{index,frame}:
      Call{index,plug(frame,links,child)}
    case other:
      other

def descend(depth: Nat, +links: Nat, +body: Expr) -> Expr:
  match depth:
    case 0n:
      Abort{}
    case 1n+n:
      Block{plug(body,links,descend(n,links,body))}

# A direct call can rebind its first argument. This only chooses
# which of two equivalent strict bindings to use (see Refine.strict_let).
def replaces(sym: Nat, rhs: Expr) -> Bool:
  match rhs:
    case Share{value}: True{}
    case Update{i,c,Revise{x,y}}: True{}
    case Update{i,c,Resize{x,y}}: True{}
    case Update{i,c,Second{x}}: True{}
    case Update{i,c,First{x}}: True{}
    case Update{i,c,Settle{x}}: True{}
    case Call{id, Let{slot, Name{prior}, body}}:
      Nat.is_eq(sym,prior)
    case _:
      False{}

def execute(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  match e:
    case SearchVia{record, field, key, narrow, target, other, column, small, wanted, start}:
      S.search_via(execute(start,env,policy),lookup(env,wanted),S.member(lookup(env,record),field),
        key,narrow,S.member(lookup(env,target),other),column,small)
    case Search{record, field, key, narrow, column, small, wanted, start}:
      S.search(execute(start,env,policy),lookup(env,wanted),S.member(lookup(env,record),field),
        key,narrow,column,small)
    case LinkedRows{record, field, key, narrow, column, small, target, other, start}:
      S.check_rows(execute(start,env,policy),S.member(lookup(env,record),field),
        key,narrow,column,small,S.member(lookup(env,target),other))
    case GuardedRows{record, field, key, narrow, column, small, target, other, test, start}:
      S.check_guarded(execute(start,env,policy),S.member(lookup(env,record),field),
        key,narrow,column,small,S.member(lookup(env,target),other),test)
    case Chain{record, field, key, narrow, gate, start}:
      S.check_path(execute(start,env,policy),S.member(lookup(env,record),field),key,narrow,gate)
    case Follow{record, field, key, narrow, gate, start}:
      S.path_end(execute(start,env,policy),S.member(lookup(env,record),field),key,narrow,gate)
    case OpenTable{record, field, target, other}:
      S.open_table(S.member(lookup(env,record),field),S.member(lookup(env,target),other))
    case Earlier{record, field, key, narrow}:
      S.earlier(S.member(lookup(env,record),field),key,narrow)
    case RowsWithin{record, field, key, narrow, target, other}:
      S.rows_within(S.member(lookup(env,record),field),key,narrow,S.member(lookup(env,target),other))
    case Bitmap{record, data, summary, after}:
      +x = lookup(env,record)
      S.bitmap(S.member(x,data),S.member(x,summary),lookup(env,after))
    case ValidViews{record, field, lo, hi, bytes}:
      +x = lookup(env,record)
      S.valid_views(S.member(x,field),lo,hi,S.member(x,bytes))
    case Reaches{record, field, routes, last, start, depth}:
      S.reaches(lookup(env,record),field,routes,last,lookup(env,start),level(env,depth))
    case Ends{record, field, routes, start}:
      S.ends(lookup(env,record),field,routes,lookup(env,start))
    case RankedLayout{record, types, nodes, key, shape}:
      +owner = lookup(env,record)
      S.ranked_layout(shape,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedRegion{record,types,nodes,key,shape,arrays,tuple,first,memo}:
      +owner = lookup(env,record)
      S.region_entry(shape,arrays,tuple,first,memo,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedClone{record,types,nodes,key,depth,shape,arrays,tuple,first,fixed,growing}:
      +owner = lookup(env,record)
      S.clone_entry(shape,arrays,tuple,first,fixed,growing,S.member(owner,nodes),S.member(owner,types),lookup(env,key),lookup(env,depth))
    case RankedStorage{record,types,nodes,key,shape,arrays,tuple,first,fixed}:
      +owner = lookup(env,record)
      S.ranked_storage(shape,arrays,tuple,first,fixed,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedImage{record, types, nodes, key, shape,arrays}:
      +owner = lookup(env,record)
      S.ranked_image(shape,arrays,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case Walk{record, field, slot, test, stop, found, step, finish}:
      S.Fault{}
    case Span{source,slot,stop,found,finish}:
      S.Fault{}
    case Across{source,body}:
      S.Fault{}
    case Step{out, state, body, rest}:
      S.resume(execute(body,env,policy),
        +a => +b => execute(rest,Bind{state,b,Bind{out,a,env}},policy))
    case GrowRecord{array, target, bytes}:
      S.grow_record(lookup(env,array),lookup(env,target),bytes)
    case ScratchByte{byte,padding}:
      S.scratch_byte(lookup(env,byte),padding)
    case CursorPrefix{result}:
      S.cursor_prefix(lookup(env,result))
    case ZeroBytes{n}:
      S.buffer(S.zero_rows(n))
    case CursorSuffix{data,start}:
      S.apply(~S.suffix,lookup(env,data),lookup(env,start))
    case SignedText{value}:
      S.signed_text(lookup(env,value))
    case SliceGroups{signed,dest,offset,input}:
      S.slice_groups(signed,lookup(env,dest),lookup(env,offset),lookup(env,input))
    case GrowScalar{array, target}:
      S.grow_scalar(lookup(env,array),lookup(env,target))
    case Loop{limit, out, state, body}:
      S.Fault{}
    case RankedTree{record,keys,links,body}:
      S.Fault{}
    case DepthTree{record,keys,links,body}:
      S.Fault{}
    case Expanded{body}:
      execute(body,env,policy)
    case Ranked{record,keys,links,body}:
      S.Fault{}
    case Limited{last,depth,body}:
      S.Fault{}
    case LimitedRows{record,table,body}:
      S.Fault{}
    case Recur{}:
      S.Fault{}
    case ShortFold{owner,cursor,acc,tmp,gate,step}:
      S.Fault{}
    case Fold{owner,cursor,acc,tmp,gate,step}:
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
    case Literal{xs}:
      S.view(xs)
    case EmptyView{}:
      S.view(Nil{})
    case EmptyBytes{}:
      S.buffer(Nil{})
    case Append{x, y}:
      S.apply(~S.splice, execute(x, env, policy), execute(y, env, policy))
    case EmptyRow{}:
      S.Good{S.PendingRow{Nil{}}}
    case MaskWord{width}:
      S.boundary(False{},width)
    case RowCell{x, y}:
      S.apply(~S.row_cell, execute(x, env, policy), execute(y, env, policy))
    case PushRow{x, y}:
      S.apply(~S.push_row, execute(x, env, policy), execute(y, env, policy))
    case Revise{x, y}:
      S.apply(~S.revise, execute(x, env, policy), execute(y, env, policy))
    case Resize{x, y}:
      S.apply(~S.resize, execute(x, env, policy), execute(y, env, policy))
    case Linked{x, y}:
      S.apply(~S.listed, execute(x, env, policy), execute(y, env, policy))
    case Push{x, y}:
      S.apply(~S.push, execute(x, env, policy), execute(y, env, policy))
    case StoreByte{x, y}:
      S.apply(~S.store_byte, execute(x, env, policy), execute(y, env, policy))
    case Unsigned{x}:
      S.unsigned(execute(x, env, policy))
    case CheckedNarrow{+w, x}:
      S.convert_unsigned(Nat.is_eq(w,32n),policy,w,execute(x, env, policy))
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
    case Settle{x}:
      S.settle(execute(x, env, policy))
    case From32{x}:
      S.from32(execute(x, env, policy))
    case Ctz64{x}:
      S.ctz64(execute(x, env, policy))
    case From64{x}:
      S.from64(execute(x, env, policy))
    case To32{x}:
      S.to32(execute(x, env, policy))
    case To64{x}:
      S.to64(execute(x, env, policy))
    case Demote{x}:
      S.demote(execute(x, env, policy))
    case Promote{x}:
      S.promote(execute(x, env, policy))
    case Ordered{x}:
      S.ordered(execute(x, env, policy))
    case WrapI8{x}:
      S.wrap_i8(execute(x, env, policy))
    case WrapI16{x}:
      S.wrap_i16(execute(x, env, policy))
    case Widen16{x}:
      S.widen16(execute(x, env, policy))
    case Cast32{x}:
      S.cast32(policy,execute(x,env,policy))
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
    case Compute32{op, x, y}:
      S.calculate_at(31n, op, False{}, policy, execute(x, env, policy), execute(y, env, policy))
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
    case Share{x}:
      execute(x, env, policy)

# Walk and Each read a bound from the environment. Loop has a fixed
# budget but its body can still contain a dynamic traversal. Pass True
# to find any expansion, False to find only those needing a scope.
# While is a primitive of execute. Search its children too, including
# call frames where an iteration can use a caller's borrowed slice.
def needs_expansion(e: Expr, +fixed: Bool) -> Bool:
  match e:
    case SearchVia{record, field, key, narrow, target, other, column, small, wanted, start}:
      needs_expansion(start,fixed)
    case Search{record, field, key, narrow, column, small, wanted, start}:
      needs_expansion(start,fixed)
    case LinkedRows{record, field, key, narrow, column, small, target, other, start}:
      needs_expansion(start,fixed)
    case GuardedRows{record, field, key, narrow, column, small, target, other, test, start}:
      needs_expansion(start,fixed)
    case Chain{record, field, key, narrow, gate, start}:
      needs_expansion(start,fixed)
    case Follow{record, field, key, narrow, gate, start}:
      needs_expansion(start,fixed)
    case Walk{record, field, slot, test, stop, found, step, finish}:
      True{}
    case Span{source,slot,stop,found,finish}:
      True{}
    case Across{source,body}:
      True{}
    case Loop{limit, out, state, body}:
      Bool.or(fixed,needs_expansion(body,fixed))
    case RankedTree{record,keys,links,body}:
      True{}
    case DepthTree{record,keys,links,body}:
      True{}
    case Ranked{record,keys,links,body}:
      True{}
    case Limited{last,depth,body}:
      True{}
    case LimitedRows{record,table,body}:
      True{}
    case Each{src, item, index, acc, body, finish}:
      True{}
    case Update{symbol, ordinal, value}:
      needs_expansion(value,fixed)
    case Length{slice}:
      needs_expansion(slice,fixed)
    case Index{slice, at}:
      Bool.or(needs_expansion(slice,fixed),needs_expansion(at,fixed))
    case Column{table, address}:
      Bool.or(needs_expansion(table,fixed),needs_expansion(address,fixed))
    case Endpoint{left, right}:
      Bool.or(needs_expansion(left,fixed),needs_expansion(right,fixed))
    case Limit{view, sum}:
      Bool.or(needs_expansion(view,fixed),needs_expansion(sum,fixed))
    case Slice{slice, bounds}:
      Bool.or(needs_expansion(slice,fixed),needs_expansion(bounds,fixed))
    case While{limit, data, op, byte}:
      Bool.or(needs_expansion(limit,fixed),needs_expansion(data,fixed))
    case Advance{record, amount}:
      Bool.or(needs_expansion(record,fixed),needs_expansion(amount,fixed))
    case Append{buffer, bytes}:
      Bool.or(needs_expansion(buffer,fixed),needs_expansion(bytes,fixed))
    case RowCell{x, y}:
      Bool.or(needs_expansion(x,fixed),needs_expansion(y,fixed))
    case PushRow{x, y}:
      Bool.or(needs_expansion(x,fixed),needs_expansion(y,fixed))
    case Revise{x, y}:
      Bool.or(needs_expansion(x,fixed),needs_expansion(y,fixed))
    case Resize{x, y}:
      Bool.or(needs_expansion(x,fixed),needs_expansion(y,fixed))
    case Linked{x, y}:
      Bool.or(needs_expansion(x,fixed),needs_expansion(y,fixed))
    case Push{buffer, byte}:
      Bool.or(needs_expansion(buffer,fixed),needs_expansion(byte,fixed))
    case StoreByte{buffer, change}:
      Bool.or(needs_expansion(buffer,fixed),needs_expansion(change,fixed))
    case Unsigned{operand}:
      needs_expansion(operand,fixed)
    case Narrow{width, operand}:
      needs_expansion(operand,fixed)
    case CheckedNarrow{width, operand}:
      needs_expansion(operand,fixed)
    case Shr{operand, count}:
      Bool.or(needs_expansion(operand,fixed),needs_expansion(count,fixed))
    case SignedShr{operand, count}:
      Bool.or(needs_expansion(operand,fixed),needs_expansion(count,fixed))
    case Step{out, state, body, rest}:
      Bool.or(needs_expansion(body,fixed),needs_expansion(rest,fixed))
    case Pair{first, second}:
      Bool.or(needs_expansion(first,fixed),needs_expansion(second,fixed))
    case First{pair}:
      needs_expansion(pair,fixed)
    case Second{pair}:
      needs_expansion(pair,fixed)
    case Settle{buffer}:
      needs_expansion(buffer,fixed)
    case From32{operand}:
      needs_expansion(operand,fixed)
    case Ctz64{operand}:
      needs_expansion(operand,fixed)
    case From64{operand}:
      needs_expansion(operand,fixed)
    case To32{operand}:
      needs_expansion(operand,fixed)
    case To64{operand}:
      needs_expansion(operand,fixed)
    case Demote{operand}:
      needs_expansion(operand,fixed)
    case Promote{operand}:
      needs_expansion(operand,fixed)
    case Ordered{operand}:
      needs_expansion(operand,fixed)
    case WrapI8{operand}:
      needs_expansion(operand,fixed)
    case WrapI16{operand}:
      needs_expansion(operand,fixed)
    case Widen16{operand}:
      needs_expansion(operand,fixed)
    case Cast32{operand}:
      needs_expansion(operand,fixed)
    case Widen32{operand}:
      needs_expansion(operand,fixed)
    case WidenUnsigned{source, target, operand}:
      needs_expansion(operand,fixed)
    case CheckedSigned{k, operand}:
      needs_expansion(operand,fixed)
    case Reinterpret{width, operand}:
      needs_expansion(operand,fixed)
    case Call{function, frame}:
      needs_expansion(frame,fixed)
    case CastU64{operand}:
      needs_expansion(operand,fixed)
    case WrapU64{operand}:
      needs_expansion(operand,fixed)
    case Not{operand}:
      needs_expansion(operand,fixed)
    case Compute32{op, left, right}:
      Bool.or(needs_expansion(left,fixed),needs_expansion(right,fixed))
    case Compute{op, check, left, right}:
      Bool.or(needs_expansion(left,fixed),needs_expansion(right,fixed))
    case Binary{op, left, right}:
      Bool.or(needs_expansion(left,fixed),needs_expansion(right,fixed))
    case If{condition, yes, no}:
      Bool.or(needs_expansion(condition,fixed),Bool.or(needs_expansion(yes,fixed),needs_expansion(no,fixed)))
    case Let{symbol, initial, rest}:
      Bool.or(needs_expansion(initial,fixed),needs_expansion(rest,fixed))
    case Return{result}:
      needs_expansion(result,fixed)
    case Block{body}:
      needs_expansion(body,fixed)
    case Share{x}:
      needs_expansion(x,fixed)
    case other:
      False{}

# Only used to size later bounded loops. Checked computations can be
# nested under a call, conversion or shared receiver. The wrapping
# evaluation preserves every successful exact value (Refine) and also
# supplies the correct receiver if a checked operation would stop early.
# The real binding still executes under the requested policy.
def sizing(value: Expr, env: Env) -> S.Value:
  execute(value,env,S.Modulo{0n})

def extend_scope(symbol: Nat, value: Expr, +env: Env) -> Env:
  Bind{symbol,sizing(value,env),env}

# A call inside a ranked walk can iterate over a byte view obtained
# from the row just read. After substituting the recursive steps,
# thread the sizing environment through each copy of the lexical
# bindings. Keep the actual reads and call frames for execute.
def rank_scopes(e: Expr, +env: Env) -> Expr:
  match e:
    case Each{+src,item,index,acc,body,finish}:
      iteration(lookup(env,src),src,item,index,acc,rank_scopes(body,env),rank_scopes(finish,env))
    case Let{+slot,initial,rest}:
      +value = rank_scopes(initial,env)
      Let{slot,value,rank_scopes(rest,extend_scope(slot,value,env))}
    case Return{result}:
      Return{rank_scopes(result,env)}
    case Binary{op,x,y}:
      Binary{op,rank_scopes(x,env),rank_scopes(y,env)}
    case Not{test}:
      Not{rank_scopes(test,env)}
    case If{test,yes,no}:
      If{rank_scopes(test,env),rank_scopes(yes,env),rank_scopes(no,env)}
    case Pair{x,y}:
      Pair{rank_scopes(x,env),rank_scopes(y,env)}
    case Block{body}:
      Block{rank_scopes(body,env)}
    case Share{value}:
      Share{rank_scopes(value,env)}
    case Call{index,frame}:
      Call{index,rank_scopes(frame,env)}
    case other:
      other

def ranked(depth: Nat, links: Nat, +body: Expr, env: Env) -> Expr:
  +tree = descend(depth,links,body)
  # A single copy with calls to the current rank cut off tells us
  # whether a dynamic iteration is left after plugging in its links.
  Bool.pick(Expr,needs_expansion(plug(body,0n,Abort{}),False{}),rank_scopes(tree,env),tree)

# A ranked caller and its nested queries use the same table extents.
# Resolve inner recursions once. The outer plug cannot capture their edges.
def resolve(e: Expr, +depth: Nat, +links: Nat) -> Expr:
  match e:
    case Ranked{_,_,_,body}:
      Expanded{descend(depth,links,body)}
    case Return{result}:
      Return{resolve(result,depth,links)}
    case Binary{op,x,y}:
      Binary{op,resolve(x,depth,links),resolve(y,depth,links)}
    case Not{test}:
      Not{resolve(test,depth,links)}
    case Let{slot,x,y}:
      Let{slot,resolve(x,depth,links),resolve(y,depth,links)}
    case If{test,yes,no}:
      If{test,resolve(yes,depth,links),resolve(no,depth,links)}
    case Pair{x,y}:
      Pair{resolve(x,depth,links),resolve(y,depth,links)}
    case Block{body}:
      Block{resolve(body,depth,links)}
    case Share{value}:
      Share{resolve(value,depth,links)}
    case Call{index,frame}:
      Call{index,resolve(frame,depth,links)}
    case other:
      other

# The explicit-depth search can revisit the same type. Its nested
# queries continue to use the independent table extents above.
def depth_budget(bound: Nat) -> Nat:
  match bound:
    case 0n: 0n
    case 1n+n: S.clone_budget(n)

# Expand bounded loops wherever a callee occurs. A loop inside an
# argument, condition or conversion has the same budget as a root loop.
# Exhaustion reaches Abort and must be excluded by the totality proof.
def expand(e: Expr, +env: Env) -> Expr:
  match e:
    case SearchVia{record, field, key, narrow, target, other, column, small, wanted, start}:
      SearchVia{record,field,key,narrow,target,other,column,small,wanted,expand(start,env)}
    case Search{record, field, key, narrow, column, small, wanted, start}:
      Search{record,field,key,narrow,column,small,wanted,expand(start,env)}
    case LinkedRows{record, field, key, narrow, column, small, target, other, start}:
      LinkedRows{record,field,key,narrow,column,small,target,other,expand(start,env)}
    case GuardedRows{record, field, key, narrow, column, small, target, other, test, start}:
      GuardedRows{record,field,key,narrow,column,small,target,other,test,expand(start,env)}
    case Chain{record, field, key, narrow, gate, start}:
      Chain{record,field,key,narrow,gate,expand(start,env)}
    case Follow{record, field, key, narrow, gate, start}:
      Follow{record,field,key,narrow,gate,expand(start,env)}
    case Walk{record, field, slot, test, stop, found, step, finish}:
      fuel = S.visits(S.member(lookup(env,record),field))
      walk(fuel,slot,expand(test,env),expand(stop,env),expand(found,env),expand(step,env),expand(finish,env))
    # A signed half-open range over an immutable slice parameter.
    # The extent bounds the expansion. The signed guard, individual
    # loads and checked increment are still ordinary expressions.
    case Span{+source,+slot,stop,found,finish}:
      fuel = S.visits(lookup(env,source))
      gate : Expr = Binary{S.SignedLt{},Name{slot},Length{Name{source}}}
      step : Expr = Compute{S.Plus{},False{},Name{slot},Integer{1n}}
      Let{slot,Integer{0n},walk(fuel,slot,gate,expand(stop,env),expand(found,env),step,expand(finish,env))}
    # One visit for each byte and a last one for the failing test. A
    # later loop in the body keeps its own trips, so seal its expansion
    # against the edges of this one.
    case Across{source,body}:
      Expanded{descend(S.visits(lookup(env,source)),0n,expand(body,env))}
    case Loop{limit, out, state, body}:
      copies(limit,out,state,expand(body,env),Abort{})
    case RankedTree{record,keys,links,body}:
      +owner = lookup(env,record)
      +depth = S.visits(S.member(owner,keys))
      +visits = S.visits(S.member(owner,links))
      descend(depth,visits,resolve(body,depth,visits))
    case DepthTree{record,keys,links,body}:
      +owner = lookup(env,record)
      +depth = S.visits(S.member(owner,keys))
      +visits = S.visits(S.member(owner,links))
      descend(depth_budget(depth),visits,resolve(body,depth,visits))
    case Ranked{record,keys,links,body}:
      +owner = lookup(env,record)
      ranked(S.visits(S.member(owner,keys)),S.visits(S.member(owner,links)),body,env)
    # Loops in the body are expanded first, so its only open edges are
    # the recursive calls. A caller cannot capture them. The parameter
    # before the depth only delays the number of calls.
    case Limited{last,+depth,body}:
      Expanded{descend(S.allowed(last,lookup(env,Nat.sub(depth,1n))),0n,expand(body,env))}
    case LimitedRows{record,table,body}:
      Expanded{descend(S.visits(S.member(lookup(env,record),table)),0n,expand(body,env))}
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
    case RowCell{x, y}:
      RowCell{expand(x,env), expand(y,env)}
    case PushRow{x, y}:
      PushRow{expand(x,env), expand(y,env)}
    case Revise{x, y}:
      Revise{expand(x,env), expand(y,env)}
    case Resize{x, y}:
      Resize{expand(x,env), expand(y,env)}
    case Linked{x, y}:
      Linked{expand(x,env), expand(y,env)}
    case Push{buffer, byte}:
      Push{expand(buffer,env), expand(byte,env)}
    case StoreByte{buffer, change}:
      StoreByte{expand(buffer,env), expand(change,env)}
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
    case Settle{buffer}:
      Settle{expand(buffer,env)}
    case From32{operand}:
      From32{expand(operand,env)}
    case Ctz64{operand}:
      Ctz64{expand(operand,env)}
    case From64{operand}:
      From64{expand(operand,env)}
    case To32{operand}:
      To32{expand(operand,env)}
    case To64{operand}:
      To64{expand(operand,env)}
    case Demote{operand}:
      Demote{expand(operand,env)}
    case Promote{operand}:
      Promote{expand(operand,env)}
    case Ordered{operand}:
      Ordered{expand(operand,env)}
    case WrapI8{operand}:
      WrapI8{expand(operand,env)}
    case WrapI16{operand}:
      WrapI16{expand(operand,env)}
    case Widen16{operand}:
      Widen16{expand(operand,env)}
    case Cast32{operand}:
      Cast32{expand(operand,env)}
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
    case Compute32{op, left, right}:
      Compute32{op, expand(left,env), expand(right,env)}
    case Compute{op, check, left, right}:
      Compute{op, check, expand(left,env), expand(right,env)}
    case Binary{op, left, right}:
      Binary{op, expand(left,env), expand(right,env)}
    case If{condition, yes, no}:
      If{expand(condition,env), expand(yes,env), expand(no,env)}
    case Let{+symbol, initial, +rest}:
      # Size loops in the scope of their actual arguments. In particular
      # the extent of a borrowed subslice need not equal any root input.
      # Only the unrolling budget comes from the sizing environment.
      # execute still evaluates every binding under its own policy.
      +value = expand(initial,env)
      # Choose before recursion. Even a discarded scope in the argument
      # of expand duplicates the entire chain of previous initializers.
      Let{symbol,value,Bool.pick(Expr,needs_expansion(rest,False{}),
        expand(rest,extend_scope(symbol,value,env)),expand(rest,env))}
    case Return{result}:
      Return{expand(result,env)}
    case Block{body}:
      Block{expand(body,env)}
    case Share{x}:
      Share{expand(x,env)}
    case other:
      other

def prepare(+e: Expr, env: Env) -> Expr:
  Bool.pick(Expr,needs_expansion(e,True{}),expand(e,env),e)

def eval(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  execute(prepare(e,env),env,policy)
