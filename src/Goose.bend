import Base
import ./Semantics.bend as S

# The pre-optimization, symbol-resolved fragment of the Goose AST.
# Symbol numbers are unique across the captured call graph.
# The parameters of a function with its own proof. Of a record it gets only
# the fields that it uses. A writer gets the buffer that it appends to.
type Frame is Data:
  Whole{slot: Nat, rest: Frame}
  Filled{slot: Nat, rest: Frame}
  Borrowed{slot: Nat, keys: List<&2,Nat>, rest: Frame}
  Complete{}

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
  Below{record: Nat, field: Nat, key: Nat, narrow: Bool, limit: Expr}
  RowsWithin{record: Nat, field: Nat, key: Nat, narrow: Bool, target: Nat, other: Nat}
  ChildLists{record: Nat, field: Nat, first: Nat, next: Nat, others: List<&2,Nat>}
  Bitmap{record: Nat, data: Nat, summary: Nat, after: Nat}
  ValidViews{record: Nat, field: Nat, lo: Nat, hi: Nat, bytes: Nat}
  ShortCells{record: Nat, field: Nat, key: Nat}
  Negatives{record: Nat, field: Nat, key: Nat}
  SingleCells{record: Nat, field: Nat}
  Reaches{record: Nat, field: Nat, routes: List<&2,S.Route>, last: Nat, start: Nat, depth: Maybe<&2,Nat>}
  Ends{record: Nat, field: Nat, routes: List<&2,S.Route>, start: Nat}
  Tours{record: Nat, field: Nat, other: Nat, hops: List<&2,S.Hop>, start: Nat}
  VisitsTwo{record: Nat, field: Nat, other: Nat, hops: List<&2,S.Hop>, last: Nat, start: Nat, depth: Maybe<&2,Nat>}
  ValidRuns{record: Nat, field: Nat, first: Nat, count: Nat, target: Nat}
  RankedLayout{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout}
  RankedRegion{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, memo: S.WidthMemo}
  RankedClone{record: Nat, types: Nat, nodes: Nat, key: Nat, depth: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, owner: Nat, growing: Nat}
  RankedStorage{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, fixed: Nat}
  RankedPrefix{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays}
  RankedTail{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, fixed: Nat, memo: S.WidthMemo, tails: S.Tails}
  RankedFrame{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays, tuple: Nat, first: Nat, fixed: Nat, memo: S.WidthMemo, tails: S.Tails, frames: S.Frames}
  RankedImage{record: Nat, types: Nat, nodes: Nat, key: Nat, shape: S.Layout, arrays: S.Arrays}
  SearchVia{record: Nat, field: Nat, key: Nat, narrow: Bool, target: Nat, other: Nat, column: Nat, small: Bool, wanted: Nat, start: Expr}
  Search{record: Nat, field: Nat, key: Nat, narrow: Bool, column: Nat, small: Bool, wanted: Nat, start: Expr}
  LinkedRows{record: Nat, field: Nat, key: Nat, narrow: Bool, column: Nat, small: Bool, target: Nat, other: Nat, start: Expr}
  GuardedRows{record: Nat, field: Nat, key: Nat, narrow: Bool, column: Nat, small: Bool, target: Nat, other: Nat, test: S.CheckChild, start: Expr}
  Chain{record: Nat, field: Nat, key: Nat, narrow: Bool, gate: S.Gate, start: Expr}
  Follow{record: Nat, field: Nat, key: Nat, narrow: Bool, gate: S.Gate, start: Expr}
  # A search that keeps the index before the current one.
  Trail{record: Nat, field: Nat, key: Nat, below: Bool, limit: Nat, previous: Nat, at: Nat}
  Walk{record: Nat, field: Nat, slot: Nat, test: Expr, stop: Expr, found: Expr, step: Expr, finish: Expr}
  # A loop whose step returns the next version of a record. One i64 local
  # counts passes. The rows of one table of an earlier record version bound
  # them, and a longer run faults.
  Passes{record: Nat, extent: Nat, field: Nat, slot: Nat, test: Expr, step: Expr, next: Expr}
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
  AsSlice{buffer: Expr}
  EmptyView{}
  Literal{bytes: List<&2,Nat>}
  Append{buffer: Expr, bytes: Expr}
  # A growing local array before its first element.
  NoRows{}
  EmptyRow{}
  MaskWord{width: Nat}
  RowCell{value: Expr, rest: Expr}
  # A new record, one declared field at a time.
  EmptyFields{}
  Fields{ordinal: Nat, value: Expr, rest: Expr}
  PushRow{table: Expr, row: Expr}
  Revise{table: Expr, change: Expr}
  Resize{table: Expr, change: Expr}
  # Any new length, not only a longer one.
  Fit{table: Expr, change: Expr}
  Clear{table: Expr}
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
  Deep{record: Nat, links: Nat, limit: Nat, body: Expr}
  Rounds{limit: Nat, body: Expr}
  Expanded{body: Expr}
  Ranked{record: Nat, keys: Nat, links: Nat, body: Expr}
  Limited{last: Nat, depth: Nat, body: Expr}
  LimitedRows{record: Nat, table: Nat, body: Expr}
  Recur{}
  ShortFold{owner: Nat, cursor: Nat, acc: Nat, tmp: Nat, gate: Expr, step: Expr}
  Fold{owner: Nat, cursor: Nat, acc: Nat, tmp: Nat, gate: Expr, step: Expr}
  Relay{owner: Nat, source: Nat, field: Nat, cursor: Nat, tmp: Nat, gate: Expr, step: Expr}
  ScratchByte{byte: Nat, padding: Nat}
  CursorPrefix{result: Nat}
  ZeroBytes{count: Nat}
  Part{slice: Expr}
  CursorSuffix{data: Nat, start: Nat}
  SignedText{value: Nat}
  SliceGroups{signed: Bool, dest: Nat, offset: Nat, input: Nat}
  GrowScalar{array: Nat, target: Nat}
  GrowRecord{array: Nat, target: Nat, bytes: List<&2,Nat>}
  GrowThrough{array: Nat, last: Nat, bytes: List<&2,Nat>}
  # Iterate over a slice parameter. A fall-through step supplies the
  # next accumulator and index. Other results leave the function.
  Each{source: Nat, item: Nat, index: Nat, acc: Nat, body: Expr, finish: Expr}
  Step{out: Nat, state: Nat, body: Expr, rest: Expr}
  Pair{first: Expr, second: Expr}
  First{pair: Expr}
  Second{pair: Expr}
  # Close a written buffer, so that a later length sees all of it.
  Settle{buffer: Expr}
  # A table without its last row. An empty table has none to give up.
  DropRow{table: Expr}
  From32{operand: Expr}
  Ctz64{operand: Expr}
  From64{operand: Expr}
  To32{operand: Expr}
  To64{operand: Expr}
  # The bytes of a local array that holds one floating-point value.
  FloatBytes{operand: Expr}
  Demote{operand: Expr}
  Promote{operand: Expr}
  Ordered{operand: Expr}
  WrapI8{operand: Expr}
  WrapI16{operand: Expr}
  Widen8{operand: Expr}
  Widen16{operand: Expr}
  # A checked i64 conversion to a signed integer of 1+top bits.
  CastInt{top: Nat, operand: Expr}
  Cast32{operand: Expr}
  Widen32{operand: Expr}
  CheckedSigned{positive_bits: Nat, operand: Expr}
  Reinterpret{width: Nat, operand: Expr}
  Call{function: Nat, frame: Expr}
  # The body of a function with its own proof. Its answers are an input of
  # the whole program, bound to a slot. See S.answered.
  Known{frame: Frame, shape: S.Shape, slot: Nat}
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

# The arguments of a function with its own proof, in the order of its
# parameters. A record is cut down to the fields that the function uses.
def given_fields(record: S.Value, keys: List<&2,Nat>) -> S.Value:
  match keys:
    case Nil{}: S.blank()
    case +key <> rest:
      +record = record
      S.put(key,S.argument(S.member(record,key)),given_fields(record,rest))

def given(frame: Frame, +env: Env) -> S.Value:
  match frame:
    case Whole{slot,rest}: S.apply(~S.pair,S.argument(lookup(env,slot)),given(rest,env))
    case Filled{slot,rest}: S.apply(~S.pair,S.contents(lookup(env,slot)),given(rest,env))
    case Borrowed{slot,keys,rest}: S.apply(~S.pair,given_fields(lookup(env,slot),keys),given(rest,env))
    case Complete{}: S.blank()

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

def passes(fuel: Nat, +record: Nat, +slot: Nat, +test: Expr, +step: Expr, +next: Expr) -> Expr:
  match fuel:
    case 0n:
      Abort{}
    case 1n+n:
      If{test,Let{record,Share{step},Let{slot,next,passes(n,record,slot,test,step,next)}},Name{record}}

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

# A list walk that hands the updated receiver to the next visit. A step
# returns (receiver, next). The row and the link are read before the
# update. Exhaustion is a fault.
def relay(fuel: Nat, +owner: Nat, +cursor: Nat, +tmp: Nat, +gate: Expr, +step: Expr) -> Expr:
  match fuel:
    case 0n:
      Abort{}
    case 1n+n:
      If{gate,Let{tmp,step,
        Let{cursor,Second{Name{tmp}},
        Let{owner,First{Name{tmp}},relay(n,owner,cursor,tmp,gate,step)}}},
        Name{owner}}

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
# A walk of an inlined callee gets the links of this query as well. If its
# own table has more rows, a long walk faults instead of answering.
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
      If{plug(test,links,child),plug(yes,links,child),plug(no,links,child)}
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
    case Update{i,c,Fit{x,y}}: True{}
    case Update{i,c,Second{x}}: True{}
    case Update{i,c,First{x}}: True{}
    case Update{i,c,Settle{x}}: True{}
    case Update{i,c,DropRow{x}}: True{}
    case Call{id, Let{slot, Name{prior}, body}}:
      Nat.is_eq(sym,prior)
    case _:
      False{}

# Only an indexed element of a table of byte slices contains an address
# followed by a payload. A local text is already a buffer.
def indexed(e: Expr) -> Bool:
  match e:
    case Index{x,y}: True{}
    case _: False{}

def slice_value(row: Bool, v: S.Value) -> S.Value:
  match row:
    case True{}: S.as_slice(v)
    case False{}: S.argument(v)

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
    case Trail{record, field, key, below, limit, previous, at}:
      S.trail(S.member(lookup(env,record),field),key,below,lookup(env,limit),lookup(env,previous),lookup(env,at))
    case OpenTable{record, field, target, other}:
      S.open_table(S.member(lookup(env,record),field),S.member(lookup(env,target),other))
    case Earlier{record, field, key, narrow}:
      S.earlier(S.member(lookup(env,record),field),key,narrow)
    case Below{record, field, key, narrow, limit}:
      S.below(execute(limit,env,policy),S.member(lookup(env,record),field),key,narrow)
    case RowsWithin{record, field, key, narrow, target, other}:
      S.rows_within(S.member(lookup(env,record),field),key,narrow,S.member(lookup(env,target),other))
    case ChildLists{record, field, first, next, others}:
      S.child_lists(S.member(lookup(env,record),field),first,next,others)
    case Bitmap{record, data, summary, after}:
      +x = lookup(env,record)
      S.bitmap(S.member(x,data),S.member(x,summary),lookup(env,after))
    case ValidViews{record, field, lo, hi, bytes}:
      +x = lookup(env,record)
      S.valid_views(S.member(x,field),lo,hi,S.member(x,bytes))
    case ShortCells{record, field, key}:
      S.short_cells(S.member(lookup(env,record),field),key)
    case Negatives{record, field, key}:
      S.negatives(S.member(lookup(env,record),field),key)
    case SingleCells{record, field}:
      S.single_cells(S.member(lookup(env,record),field))
    case Reaches{record, field, routes, last, start, depth}:
      S.reaches(lookup(env,record),field,routes,last,lookup(env,start),level(env,depth))
    case Ends{record, field, routes, start}:
      S.ends(lookup(env,record),field,routes,lookup(env,start))
    case Tours{record, field, other, hops, start}:
      S.tours(lookup(env,record),field,other,hops,lookup(env,start))
    case VisitsTwo{record, field, other, hops, last, start, depth}:
      S.visits_two(lookup(env,record),field,other,hops,last,lookup(env,start),level(env,depth))
    case ValidRuns{record, field, first, count, target}:
      +x = lookup(env,record)
      S.valid_runs(S.member(x,field),first,count,S.member(x,target))
    case RankedLayout{record, types, nodes, key, shape}:
      +owner = lookup(env,record)
      S.ranked_layout(shape,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedRegion{record,types,nodes,key,shape,arrays,tuple,first,memo}:
      +owner = lookup(env,record)
      S.region_entry(shape,arrays,tuple,first,memo,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedClone{record,types,nodes,key,depth,shape,arrays,tuple,first,fixed,growing}:
      +owner = lookup(env,record)
      S.clone_entry(shape,arrays,tuple,first,fixed,growing,S.member(owner,nodes),S.member(owner,types),lookup(env,key),lookup(env,depth))
    case RankedTail{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails}:
      +owner = lookup(env,record)
      S.ranked_tail(shape,arrays,tuple,first,fixed,memo,tails,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedFrame{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails,frames}:
      +owner = lookup(env,record)
      S.ranked_frame(shape,arrays,tuple,first,fixed,memo,tails,frames,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedStorage{record,types,nodes,key,shape,arrays,tuple,first,fixed}:
      +owner = lookup(env,record)
      S.ranked_storage(shape,arrays,tuple,first,fixed,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedPrefix{record,types,nodes,key,shape,arrays}:
      +owner = lookup(env,record)
      S.prefix_entry(shape,arrays,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case RankedImage{record, types, nodes, key, shape,arrays}:
      +owner = lookup(env,record)
      S.ranked_image(shape,arrays,S.member(owner,nodes),S.member(owner,types),lookup(env,key))
    case Walk{record, field, slot, test, stop, found, step, finish}:
      S.Fault{}
    case Passes{record,extent,field,slot,test,step,next}:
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
    case GrowThrough{array, last, bytes}:
      S.grow_through(lookup(env,array),lookup(env,last),bytes)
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
    case Deep{record,links,limit,body}:
      S.Fault{}
    case Rounds{limit,body}:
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
    case Relay{owner,source,field,cursor,tmp,gate,step}:
      S.Fault{}
    case Each{src, item, index, acc, body, finish}:
      S.Fault{}
    case Abort{}:
      S.Fault{}
    case Name{sym}:
      lookup(env, sym)
    case Known{frame, shape, slot}:
      S.answered(shape, lookup(env, slot), given(frame, env))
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
    case AsSlice{+xs}:
      slice_value(indexed(xs), execute(xs, env, policy))
    case Part{xs}:
      S.part(execute(xs, env, policy))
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
    case NoRows{}:
      S.table(Nil{})
    case EmptyRow{}:
      S.Good{S.PendingRow{Nil{}}}
    case MaskWord{width}:
      S.boundary(False{},width)
    case RowCell{x, y}:
      S.apply(~S.row_cell, execute(x, env, policy), execute(y, env, policy))
    case EmptyFields{}:
      S.blank()
    case Fields{i, x, y}:
      S.put(i, execute(x, env, policy), execute(y, env, policy))
    case PushRow{x, y}:
      S.apply(~S.push_row, execute(x, env, policy), execute(y, env, policy))
    case Revise{x, y}:
      S.apply(~S.revise, execute(x, env, policy), execute(y, env, policy))
    case Resize{x, y}:
      S.apply(~S.resize, execute(x, env, policy), execute(y, env, policy))
    case Fit{x, y}:
      S.apply(~S.fit, execute(x, env, policy), execute(y, env, policy))
    case Clear{x}:
      S.clear(execute(x, env, policy))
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
    case DropRow{x}:
      S.drop_row(execute(x, env, policy))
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
    case FloatBytes{x}:
      S.float_bytes(execute(x, env, policy))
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
    case Widen8{x}:
      S.widen8(execute(x, env, policy))
    case CastInt{k, x}:
      S.cast_int(policy,k,execute(x, env, policy))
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
def expands(e: Expr, +fixed: Bool, +tables: Bool) -> Bool:
  match e:
    case SearchVia{record, field, key, narrow, target, other, column, small, wanted, start}:
      expands(start,fixed,tables)
    case Search{record, field, key, narrow, column, small, wanted, start}:
      expands(start,fixed,tables)
    case LinkedRows{record, field, key, narrow, column, small, target, other, start}:
      expands(start,fixed,tables)
    case GuardedRows{record, field, key, narrow, column, small, target, other, test, start}:
      expands(start,fixed,tables)
    case Chain{record, field, key, narrow, gate, start}:
      expands(start,fixed,tables)
    case Follow{record, field, key, narrow, gate, start}:
      expands(start,fixed,tables)
    case Below{record, field, key, narrow, limit}:
      expands(limit,fixed,tables)
    case Walk{record, field, slot, test, stop, found, step, finish}:
      Bool.or(tables,Bool.or(expands(test,fixed,tables),Bool.or(expands(stop,fixed,tables),
        Bool.or(expands(found,fixed,tables),Bool.or(expands(step,fixed,tables),expands(finish,fixed,tables))))))
    # Its step can bind the record that bounds it, so size it in scope.
    case Passes{record,extent,field,slot,test,step,next}:
      True{}
    case Span{source,slot,stop,found,finish}:
      True{}
    case Across{source,body}:
      True{}
    case Loop{limit, out, state, body}:
      Bool.or(fixed,expands(body,fixed,tables))
    case RankedTree{record,keys,links,body}:
      True{}
    case DepthTree{record,keys,links,body}:
      True{}
    case Deep{record,links,limit,body}:
      True{}
    case Rounds{limit,body}:
      True{}
    case Ranked{record,keys,links,body}:
      True{}
    case Limited{last,depth,body}:
      True{}
    case LimitedRows{record,table,body}:
      True{}
    case Each{src, item, index, acc, body, finish}:
      True{}
    case Relay{owner,source,field,cursor,tmp,gate,step}:
      True{}
    case Update{symbol, ordinal, value}:
      expands(value,fixed,tables)
    case Length{slice}:
      expands(slice,fixed,tables)
    case AsSlice{buffer}:
      expands(buffer,fixed,tables)
    case Part{slice}:
      expands(slice,fixed,tables)
    case Index{slice, at}:
      Bool.or(expands(slice,fixed,tables),expands(at,fixed,tables))
    case Column{table, address}:
      Bool.or(expands(table,fixed,tables),expands(address,fixed,tables))
    case Endpoint{left, right}:
      Bool.or(expands(left,fixed,tables),expands(right,fixed,tables))
    case Limit{view, sum}:
      Bool.or(expands(view,fixed,tables),expands(sum,fixed,tables))
    case Slice{slice, bounds}:
      Bool.or(expands(slice,fixed,tables),expands(bounds,fixed,tables))
    case While{limit, data, op, byte}:
      Bool.or(expands(limit,fixed,tables),expands(data,fixed,tables))
    case Advance{record, amount}:
      Bool.or(expands(record,fixed,tables),expands(amount,fixed,tables))
    case Append{buffer, bytes}:
      Bool.or(expands(buffer,fixed,tables),expands(bytes,fixed,tables))
    case RowCell{x, y}:
      Bool.or(expands(x,fixed,tables),expands(y,fixed,tables))
    case Fields{i, x, y}:
      Bool.or(expands(x,fixed,tables),expands(y,fixed,tables))
    case PushRow{x, y}:
      Bool.or(expands(x,fixed,tables),expands(y,fixed,tables))
    case Revise{x, y}:
      Bool.or(expands(x,fixed,tables),expands(y,fixed,tables))
    case Resize{x, y}:
      Bool.or(expands(x,fixed,tables),expands(y,fixed,tables))
    case Fit{x, y}:
      Bool.or(expands(x,fixed,tables),expands(y,fixed,tables))
    case Clear{x}:
      expands(x,fixed,tables)
    case Linked{x, y}:
      Bool.or(expands(x,fixed,tables),expands(y,fixed,tables))
    case Push{buffer, byte}:
      Bool.or(expands(buffer,fixed,tables),expands(byte,fixed,tables))
    case StoreByte{buffer, change}:
      Bool.or(expands(buffer,fixed,tables),expands(change,fixed,tables))
    case Unsigned{operand}:
      expands(operand,fixed,tables)
    case Narrow{width, operand}:
      expands(operand,fixed,tables)
    case CheckedNarrow{width, operand}:
      expands(operand,fixed,tables)
    case Shr{operand, count}:
      Bool.or(expands(operand,fixed,tables),expands(count,fixed,tables))
    case SignedShr{operand, count}:
      Bool.or(expands(operand,fixed,tables),expands(count,fixed,tables))
    case Step{out, state, body, rest}:
      Bool.or(expands(body,fixed,tables),expands(rest,fixed,tables))
    case Pair{first, second}:
      Bool.or(expands(first,fixed,tables),expands(second,fixed,tables))
    case First{pair}:
      expands(pair,fixed,tables)
    case Second{pair}:
      expands(pair,fixed,tables)
    case Settle{buffer}:
      expands(buffer,fixed,tables)
    case DropRow{table}:
      expands(table,fixed,tables)
    case From32{operand}:
      expands(operand,fixed,tables)
    case Ctz64{operand}:
      expands(operand,fixed,tables)
    case From64{operand}:
      expands(operand,fixed,tables)
    case To32{operand}:
      expands(operand,fixed,tables)
    case To64{operand}:
      expands(operand,fixed,tables)
    case FloatBytes{operand}:
      expands(operand,fixed,tables)
    case Demote{operand}:
      expands(operand,fixed,tables)
    case Promote{operand}:
      expands(operand,fixed,tables)
    case Ordered{operand}:
      expands(operand,fixed,tables)
    case WrapI8{operand}:
      expands(operand,fixed,tables)
    case WrapI16{operand}:
      expands(operand,fixed,tables)
    case Widen8{operand}:
      expands(operand,fixed,tables)
    case CastInt{k, operand}:
      expands(operand,fixed,tables)
    case Widen16{operand}:
      expands(operand,fixed,tables)
    case Cast32{operand}:
      expands(operand,fixed,tables)
    case Widen32{operand}:
      expands(operand,fixed,tables)
    case WidenUnsigned{source, target, operand}:
      expands(operand,fixed,tables)
    case CheckedSigned{k, operand}:
      expands(operand,fixed,tables)
    case Reinterpret{width, operand}:
      expands(operand,fixed,tables)
    case Call{function, frame}:
      expands(frame,fixed,tables)
    case CastU64{operand}:
      expands(operand,fixed,tables)
    case WrapU64{operand}:
      expands(operand,fixed,tables)
    case Not{operand}:
      expands(operand,fixed,tables)
    case Compute32{op, left, right}:
      Bool.or(expands(left,fixed,tables),expands(right,fixed,tables))
    case Compute{op, check, left, right}:
      Bool.or(expands(left,fixed,tables),expands(right,fixed,tables))
    case Binary{op, left, right}:
      Bool.or(expands(left,fixed,tables),expands(right,fixed,tables))
    case If{condition, yes, no}:
      Bool.or(expands(condition,fixed,tables),Bool.or(expands(yes,fixed,tables),expands(no,fixed,tables)))
    case Let{symbol, initial, rest}:
      Bool.or(expands(initial,fixed,tables),expands(rest,fixed,tables))
    case Return{result}:
      expands(result,fixed,tables)
    case Block{body}:
      expands(body,fixed,tables)
    case Share{x}:
      expands(x,fixed,tables)
    case other:
      False{}

def needs_expansion(e: Expr, fixed: Bool) -> Bool:
  expands(e,fixed,True{})

# Only used to size later bounded loops. Checked computations can be
# nested under a call, conversion or shared receiver. The wrapping
# evaluation preserves every successful exact value (Refine) and also
# supplies the correct receiver if a checked operation would stop early.
# The real binding still executes under the requested policy.
def sizing(value: Expr, env: Env) -> S.Value:
  execute(value,env,S.Modulo{0n})

def extend_scope(symbol: Nat, value: Expr, +env: Env) -> Env:
  Bind{symbol,sizing(value,env),env}

# A ranked caller and its nested queries use the same table extents.
# Resolve inner recursions once. The outer plug cannot capture their edges.
def resolve(e: Expr, +depth: Nat, +links: Nat) -> Expr:
  match e:
    case Ranked{_,_,_,body}:
      Expanded{descend(depth,links,body)}
    case RankedTree{_,_,_,body}:
      Expanded{descend(depth,links,resolve(body,depth,links))}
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
    case ShortFold{owner,cursor,acc,tmp,gate,step}:
      ShortFold{owner,cursor,acc,tmp,gate,resolve(step,depth,links)}
    case other:
      other

# The explicit-depth search can revisit the same type. Its nested
# queries continue to use the independent table extents above.
def depth_budget(bound: Nat) -> Nat:
  match bound:
    case 0n: 0n
    case 1n+n: S.clone_budget(n)

# A plain walk inside a visit is bounded by the rows of its record. Its
# size is the same at every visit unless a visit adds rows, and then the
# evaluation faults. Any other loop can depend on the row just read.
def dynamic_walk(test: Expr, stop: Expr, found: Expr, step: Expr, finish: Expr) -> Bool:
  Bool.or(expands(stop,False{},False{}),Bool.or(expands(found,False{},False{}),
    Bool.or(expands(test,False{},False{}),Bool.or(expands(step,False{},False{}),expands(finish,False{},False{})))))

# Expand bounded loops wherever a callee occurs. A loop inside an
# argument, condition or conversion has the same budget as a root loop.
# Exhaustion reaches Abort and must be excluded by the totality proof.
# A walk or a ranked query can call a function that iterates over a view
# obtained from the row just read. Substitute the steps first, then thread
# the sizing environment through each copy of the lexical bindings. Here
# `scoped` keeps every binding, without searching the rest of the visits.
def unfold(+n: Nat, +scoped: Bool, e: Expr, +env: Env) -> Expr:
  match n e:
    case _ SearchVia{record, field, key, narrow, target, other, column, small, wanted, start}:
      SearchVia{record,field,key,narrow,target,other,column,small,wanted,unfold(n,scoped,start,env)}
    case _ Search{record, field, key, narrow, column, small, wanted, start}:
      Search{record,field,key,narrow,column,small,wanted,unfold(n,scoped,start,env)}
    case _ LinkedRows{record, field, key, narrow, column, small, target, other, start}:
      LinkedRows{record,field,key,narrow,column,small,target,other,unfold(n,scoped,start,env)}
    case _ GuardedRows{record, field, key, narrow, column, small, target, other, test, start}:
      GuardedRows{record,field,key,narrow,column,small,target,other,test,unfold(n,scoped,start,env)}
    case _ Chain{record, field, key, narrow, gate, start}:
      Chain{record,field,key,narrow,gate,unfold(n,scoped,start,env)}
    case _ Follow{record, field, key, narrow, gate, start}:
      Follow{record,field,key,narrow,gate,unfold(n,scoped,start,env)}
    case _ Below{record, field, key, narrow, limit}:
      Below{record,field,key,narrow,unfold(n,scoped,limit,env)}
    case 0n Walk{_,_,_,_,_,_,_,_}:
      Abort{}
    case 1n+ +k Walk{record, field, +slot, +test, +stop, +found, +step, +finish}:
      +fuel = S.visits(S.member(lookup(env,record),field))
      # A callee can traverse a view or a table that depends on the
      # cursor. Size it again in the scope of each visit, as for Ranked.
      Bool.pick(Expr,dynamic_walk(test,stop,found,step,finish),
        unfold(k,True{},walk(fuel,slot,test,stop,found,step,finish),env),
        walk(fuel,slot,unfold(1n+k,scoped,test,env),unfold(1n+k,scoped,stop,env),unfold(1n+k,scoped,found,env),unfold(1n+k,scoped,step,env),unfold(1n+k,scoped,finish,env)))
    case 0n Passes{_,_,_,_,_,_,_}:
      Abort{}
    # The step names the record of its own visit. If it walks one of the
    # tables of that record, size it there.
    case 1n+ +k Passes{+record, extent, field, +slot, +test, +step, +next}:
      +fuel = S.visits(S.member(lookup(env,extent),field))
      Bool.pick(Expr,Bool.or(expands(test,False{},False{}),Bool.or(expands(step,False{},True{}),expands(next,False{},False{}))),
        unfold(k,True{},passes(fuel,record,slot,test,step,next),env),
        passes(fuel,record,slot,unfold(1n+k,scoped,test,env),unfold(1n+k,scoped,step,env),unfold(1n+k,scoped,next,env)))
    # The rows linked at the first visit bound the visits, also when the
    # updates append to that table.
    case _ Relay{+owner,source,field,cursor,tmp,gate,step}:
      fuel = S.visits(S.member(lookup(env,source),field))
      relay(fuel,owner,cursor,tmp,unfold(n,scoped,gate,env),unfold(n,scoped,step,env))
    # A signed half-open range over an immutable slice parameter.
    # The extent bounds the expansion. The signed guard, individual
    # loads and checked increment are still ordinary expressions.
    case _ Span{+source,+slot,stop,found,finish}:
      fuel = S.visits(lookup(env,source))
      gate : Expr = Binary{S.SignedLt{},Name{slot},Length{Name{source}}}
      step : Expr = Compute{S.Plus{},False{},Name{slot},Integer{1n}}
      Let{slot,Integer{0n},walk(fuel,slot,gate,unfold(n,scoped,stop,env),unfold(n,scoped,found,env),step,unfold(n,scoped,finish,env))}
    # One visit for each byte and a last one for the failing test. A
    # later loop in the body keeps its own trips, so seal its expansion
    # against the edges of this one.
    case _ Across{source,body}:
      Expanded{descend(S.visits(lookup(env,source)),0n,unfold(n,scoped,body,env))}
    case _ Loop{limit, out, state, body}:
      copies(limit,out,state,unfold(n,scoped,body,env),Abort{})
    case _ RankedTree{record,keys,links,body}:
      +owner = lookup(env,record)
      +depth = S.visits(S.member(owner,keys))
      +visits = S.visits(S.member(owner,links))
      descend(depth,visits,resolve(body,depth,visits))
    case _ DepthTree{record,keys,links,body}:
      +owner = lookup(env,record)
      +depth = S.visits(S.member(owner,keys))
      +visits = S.visits(S.member(owner,links))
      descend(depth_budget(depth),visits,resolve(body,depth,visits))
    # The function tests its own depth argument, so the number of nested
    # calls does not depend on a table. Every call gets a fresh traversal
    # of the link table. A call below the limit cannot execute.
    case _ Deep{record,links,limit,body}:
      +visits = S.visits(S.member(lookup(env,record),links))
      descend(S.paced(visits,limit),visits,body)
    # Loops in the body are expanded first, so its only open edges are
    # the recursive calls. A caller cannot capture them. The parameter
    # before the depth only delays the number of calls.
    case _ Limited{last,+depth,body}:
      Expanded{descend(S.allowed(last,lookup(env,Nat.sub(depth,1n))),0n,unfold(n,scoped,body,env))}
    case _ LimitedRows{record,table,body}:
      Expanded{descend(S.visits(S.member(lookup(env,record),table)),0n,unfold(n,scoped,body,env))}
    # A loop over integers with a literal limit. Recur starts the next
    # round with the current values of its locals. The body has no table
    # traversal of its own.
    case _ Rounds{limit,body}:
      descend(limit,0n,body)
    case 0n Ranked{_,_,_,_}:
      Abort{}
    case 1n+ +k Ranked{record,keys,links,+body}:
      +owner = lookup(env,record)
      +tree = descend(S.visits(S.member(owner,keys)),S.visits(S.member(owner,links)),body)
      # A single copy with calls to the current rank cut off tells us
      # whether a dynamic iteration is left after plugging in its links.
      Bool.pick(Expr,needs_expansion(plug(body,0n,Abort{}),False{}),unfold(k,True{},tree,env),tree)
    case _ Each{+src, item, index, acc, body, finish}:
      iteration(lookup(env,src),src,item,index,acc,unfold(n,scoped,body,env),unfold(n,scoped,finish,env))
    case _ Update{symbol, ordinal, value}:
      Update{symbol, ordinal, unfold(n,scoped,value,env)}
    case _ Length{slice}:
      Length{unfold(n,scoped,slice,env)}
    case _ AsSlice{buffer}:
      AsSlice{unfold(n,scoped,buffer,env)}
    case _ Part{slice}:
      Part{unfold(n,scoped,slice,env)}
    case _ Index{slice, at}:
      Index{unfold(n,scoped,slice,env), unfold(n,scoped,at,env)}
    case _ Column{table, address}:
      Column{unfold(n,scoped,table,env), unfold(n,scoped,address,env)}
    case _ Endpoint{left, right}:
      Endpoint{unfold(n,scoped,left,env), unfold(n,scoped,right,env)}
    case _ Limit{view, sum}:
      Limit{unfold(n,scoped,view,env), unfold(n,scoped,sum,env)}
    case _ Slice{slice, bounds}:
      Slice{unfold(n,scoped,slice,env), unfold(n,scoped,bounds,env)}
    case _ While{limit, data, op, byte}:
      While{unfold(n,scoped,limit,env), unfold(n,scoped,data,env), op, byte}
    case _ Advance{record, amount}:
      Advance{unfold(n,scoped,record,env), unfold(n,scoped,amount,env)}
    case _ Append{buffer, bytes}:
      Append{unfold(n,scoped,buffer,env), unfold(n,scoped,bytes,env)}
    case _ RowCell{x, y}:
      RowCell{unfold(n,scoped,x,env), unfold(n,scoped,y,env)}
    case _ Fields{i, x, y}:
      Fields{i, unfold(n,scoped,x,env), unfold(n,scoped,y,env)}
    case _ PushRow{x, y}:
      PushRow{unfold(n,scoped,x,env), unfold(n,scoped,y,env)}
    case _ Revise{x, y}:
      Revise{unfold(n,scoped,x,env), unfold(n,scoped,y,env)}
    case _ Resize{x, y}:
      Resize{unfold(n,scoped,x,env), unfold(n,scoped,y,env)}
    case _ Fit{x, y}:
      Fit{unfold(n,scoped,x,env), unfold(n,scoped,y,env)}
    case _ Clear{x}:
      Clear{unfold(n,scoped,x,env)}
    case _ Linked{x, y}:
      Linked{unfold(n,scoped,x,env), unfold(n,scoped,y,env)}
    case _ Push{buffer, byte}:
      Push{unfold(n,scoped,buffer,env), unfold(n,scoped,byte,env)}
    case _ StoreByte{buffer, change}:
      StoreByte{unfold(n,scoped,buffer,env), unfold(n,scoped,change,env)}
    case _ Unsigned{operand}:
      Unsigned{unfold(n,scoped,operand,env)}
    case _ Narrow{width, operand}:
      Narrow{width, unfold(n,scoped,operand,env)}
    case _ CheckedNarrow{width, operand}:
      CheckedNarrow{width, unfold(n,scoped,operand,env)}
    case _ Shr{operand, count}:
      Shr{unfold(n,scoped,operand,env), unfold(n,scoped,count,env)}
    case _ SignedShr{operand, count}:
      SignedShr{unfold(n,scoped,operand,env), unfold(n,scoped,count,env)}
    case _ Step{out, state, body, rest}:
      Step{out, state, unfold(n,scoped,body,env), unfold(n,scoped,rest,env)}
    case _ Pair{first, second}:
      Pair{unfold(n,scoped,first,env), unfold(n,scoped,second,env)}
    case _ First{pair}:
      First{unfold(n,scoped,pair,env)}
    case _ Second{pair}:
      Second{unfold(n,scoped,pair,env)}
    case _ Settle{buffer}:
      Settle{unfold(n,scoped,buffer,env)}
    case _ DropRow{table}:
      DropRow{unfold(n,scoped,table,env)}
    case _ From32{operand}:
      From32{unfold(n,scoped,operand,env)}
    case _ Ctz64{operand}:
      Ctz64{unfold(n,scoped,operand,env)}
    case _ From64{operand}:
      From64{unfold(n,scoped,operand,env)}
    case _ To32{operand}:
      To32{unfold(n,scoped,operand,env)}
    case _ To64{operand}:
      To64{unfold(n,scoped,operand,env)}
    case _ FloatBytes{operand}:
      FloatBytes{unfold(n,scoped,operand,env)}
    case _ Demote{operand}:
      Demote{unfold(n,scoped,operand,env)}
    case _ Promote{operand}:
      Promote{unfold(n,scoped,operand,env)}
    case _ Ordered{operand}:
      Ordered{unfold(n,scoped,operand,env)}
    case _ WrapI8{operand}:
      WrapI8{unfold(n,scoped,operand,env)}
    case _ WrapI16{operand}:
      WrapI16{unfold(n,scoped,operand,env)}
    case _ Widen8{operand}:
      Widen8{unfold(n,scoped,operand,env)}
    case _ CastInt{k, operand}:
      CastInt{k, unfold(n,scoped,operand,env)}
    case _ Widen16{operand}:
      Widen16{unfold(n,scoped,operand,env)}
    case _ Cast32{operand}:
      Cast32{unfold(n,scoped,operand,env)}
    case _ Widen32{operand}:
      Widen32{unfold(n,scoped,operand,env)}
    case _ WidenUnsigned{source, target, operand}:
      WidenUnsigned{source,target,unfold(n,scoped,operand,env)}
    case _ CheckedSigned{k, operand}:
      CheckedSigned{k,unfold(n,scoped,operand,env)}
    case _ Reinterpret{width, operand}:
      Reinterpret{width, unfold(n,scoped,operand,env)}
    case _ Call{function, frame}:
      Call{function, unfold(n,scoped,frame,env)}
    case _ CastU64{operand}:
      CastU64{unfold(n,scoped,operand,env)}
    case _ WrapU64{operand}:
      WrapU64{unfold(n,scoped,operand,env)}
    case _ Not{operand}:
      Not{unfold(n,scoped,operand,env)}
    case _ Compute32{op, left, right}:
      Compute32{op, unfold(n,scoped,left,env), unfold(n,scoped,right,env)}
    case _ Compute{op, check, left, right}:
      Compute{op, check, unfold(n,scoped,left,env), unfold(n,scoped,right,env)}
    case _ Binary{op, left, right}:
      Binary{op, unfold(n,scoped,left,env), unfold(n,scoped,right,env)}
    case _ If{condition, yes, no}:
      If{unfold(n,scoped,condition,env), unfold(n,scoped,yes,env), unfold(n,scoped,no,env)}
    case _ Let{+symbol, initial, +rest}:
      # Size loops in the scope of their actual arguments. In particular
      # the extent of a borrowed subslice need not equal any root input.
      # Only the unrolling budget comes from the sizing environment.
      # execute still evaluates every binding under its own policy.
      +value = unfold(n,scoped,initial,env)
      # Choose before recursion. Even a discarded scope in the argument
      # of expand duplicates the entire chain of previous initializers.
      Let{symbol,value,Bool.pick(Expr,Bool.or(scoped,needs_expansion(rest,False{})),
        unfold(n,scoped,rest,extend_scope(symbol,value,env)),unfold(n,scoped,rest,env))}
    case _ Return{result}:
      Return{unfold(n,scoped,result,env)}
    case _ Block{body}:
      Block{unfold(n,scoped,body,env)}
    case _ Share{x}:
      Share{unfold(n,scoped,x,env)}
    case _ other:
      other

# Substituting recursive steps or loop visits can expose another dynamic
# loop inside a callee. This bounds how deeply such loops can be nested in
# the source text. The number of visits always comes from the tables.
def nesting() -> Nat:
  15n

def expand(e: Expr, env: Env) -> Expr:
  unfold(1n+nesting(),False{},e,env)

# Expand the visits or recursive steps substituted for one dynamic loop.
def rank_scopes(e: Expr, env: Env) -> Expr:
  unfold(nesting(),True{},e,env)

def prepare(+e: Expr, env: Env) -> Expr:
  Bool.pick(Expr,needs_expansion(e,True{}),expand(e,env),e)

def larger(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n n: n
    case 1n+n 0n: 1n+n
    case 1n+n 1n+k: 1n+larger(n,k)

# The most visits that preparation gives a traversal of the text, wherever
# a caller binds it. This bounds the trips of each compiled loop. The rest
# of a traversal is in its own body and is not searched for another one. A
# machine that runs out of trips faults, so any other number is safe too.
def trips(e: Expr, +env: Env) -> Nat:
  match e:
    case Let{+slot, +x, rest}:
      larger(trips(x,env),trips(rest,extend_scope(slot,x,env)))
    case If{test, yes, no}:
      larger(trips(yes,env),trips(no,env))
    case Block{body}: trips(body,env)
    case Call{index, frame}: trips(frame,env)
    case Update{symbol, ordinal, value}: trips(value,env)
    case Return{result}: trips(result,env)
    case Share{value}: trips(value,env)
    case Across{source, body}: S.visits(lookup(env,source))
    case _: 0n

def eval(e: Expr, +env: Env, +policy: S.Policy) -> S.Value:
  execute(prepare(e,env),env,policy)
