import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./Backedge.bend as Edge
import ./Chains.bend as C
import ./Iteration.bend as I
import ./LAWS.bend as A
import ./PathSource.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  no : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

# Candidate layouts for the three observed tables. Target.execution
# checks the entire initial local state against the independent ABI
# projection. The loop equalities below also check every load address.
def node_field(gate: S.Gate, rest: W.Slot) -> W.Slot:
  match gate:
    case S.Both{first,S.BitSet{k,b}}:
      W.Column{8n,1n,W.Word{},rest}
    case _:
      W.Column{0n,0n,W.Word{},rest}

def node_columns(gate: S.Gate) -> W.Slot:
  node_field(gate,W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},W.Unknown{}}})

def table(field: Nat, xs: List<&2,List<&2,Nat>>, d: Nat, h: Nat) -> W.Slot:
  match field:
    case 4n:
      W.Cell{16n,W.Header{h,W.Rows{d,64n,node_columns(A.gate()),xs}},W.Unknown{}}
    case 5n:
      cols : W.Slot = W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}
      W.Cell{20n,W.Header{h,W.Rows{d,180n,cols,xs}},W.Unknown{}}
    case 9n:
      cols : W.Slot = W.Column{270n,30n,W.Word{},W.Unknown{}}
      W.Cell{256n,W.Inline{W.Rows{d,704n,cols,xs}},W.Unknown{}}
    case _:
      W.Unknown{}

def layout(xs: List<&2,List<&2,Nat>>, a: Nat, p: Nat, d: Nat, h: Nat) -> W.Locals:
  W.SetAt{1n,W.Long{a},W.SetAt{0n,W.Record{p,0n,table(A.field(),xs,d,h)},W.BaseLocals{}}}

def start(xs: List<&2,List<&2,Nat>>, +a: Nat, p: Nat, d: Nat, h: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{a},W.SetAt{5n,W.Saved{},layout(xs,a,p,d,h)}}

def record(xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat) -> W.Slot:
  W.get(layout(xs,0n,p,d,h),0n)

def descriptor(record: W.Slot) -> W.Slot:
  match record:
    case W.Record{p,at,W.Cell{+k,W.Inline{rows},rest}}:
      W.Record{p,k,W.Cell{k,W.Inline{rows},rest}}
    case W.Record{p,at,W.Cell{k,v,rest}}:
      v
    case _:
      W.Unknown{}

def payload(header: W.Slot) -> W.Slot:
  match header:
    case W.Record{p,at,W.Cell{k,W.Inline{v},rest}}:
      v
    case W.Header{ptr,v}:
      v
    case _:
      W.Unknown{}

# Locals 0, 3 and 5 carry the borrowed record, cursor and saved stack
# pointer. The rest can contain any assignment history at re-entry.
def ready(xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record(xs,p,d,h),ls}}}}}}}}}

def run(n: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, +m: Nat,
        i: Nat, ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(xs,p,d,h,i,ls),m),1n+S.rows(xs),m)

def enter(+xs: List<&2,List<&2,Nat>>, +a: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.walk(Target.code(),layout(xs,a,p,d,h),m,xs) ==
   run(S.rows(xs),xs,p,d,h,m,a,start(xs,a,p,d,h)) : S.Value}:
  +ls = ready(xs,p,d,h,a,start(xs,a,p,d,h))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(Target.code(),layout(xs,a,p,d,h),m,xs) == finish(_,limit,m) : S.Value}
  {==}

def single(+order: Cmp, b: Bool, +i: Nat, again: S.Value) -> S.Value:
  Q.load(1n,order,S.choose(S.bit(Bool.not(b)),S.word(i),Q.load(1n,order,again)))

def guard(gate: S.Gate, +row: List<&2,Nat>, +order: Cmp, +i: Nat, again: S.Value) -> S.Value:
  match gate:
    case S.Both{a,b}:
      Q.load(1n,order,S.choose(S.bit(S.follows(a,i,row)),
        single(order,S.follows(b,i,row),i,again),S.word(i)))
    case g:
      single(order,S.follows(g,i,row),i,again)

def skip_zero(g: S.Gate) -> Bool:
  match g:
    case S.Both{S.AboveZero{},rest}:
      True{}
    case _:
      False{}

def enabled(skip: Bool, sign: Cmp) -> Bool:
  match skip:
    case True{}:
      Cmp.is_gt(sign)
    case False{}:
      Cmp.is_ge(sign)

def sentinel(skip: Bool, sign: Cmp) -> Bool:
  match skip:
    case True{}:
      Cmp.is_le(sign)
    case False{}:
      Cmp.is_lt(sign)

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, again: S.Value) -> S.Value:
  S.choose(S.bit(enabled(skip_zero(A.gate()),Z.compare(i,0n))),
    guard(S.row_gate(A.gate()),S.row_at(xs,i),Nat.cmp(i,S.rows(xs)),i,again),S.word(i))

def cached(+header: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{4n,payload(header),W.SetAt{6n,header,ls}}

def reads(gate: S.Gate, +header: W.Slot, ls: W.Locals) -> W.Locals:
  match gate:
    case S.Both{a,b}:
      cached(header,cached(header,cached(header,ls)))
    case _:
      cached(header,cached(header,ls))

def registers(+xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{P.next(xs,i)},reads(S.row_gate(A.gate()),descriptor(record(xs,p,d,h)),ready(xs,p,d,h,i,ls))}

def stop(+xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {run(0n,xs,p,d,h,m,i,ls) == one(xs,i,S.Fault{}) : S.Value}:
  {==}

def step(+n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
         +i: Nat, +ls: W.Locals) ->
  {run(1n+n,xs,p,d,h,m,i,ls) ==
    one(xs,i,run(n,xs,p,d,h,m,P.next(xs,i),registers(xs,p,d,h,i,ls))) : S.Value}:
  {==}

def checked(+order: Cmp, +b: Bool, +i: Nat, +v: S.Value) ->
  {single(order,b,i,v) == C.select(False{},Cmp.is_lt(order),b,i,v) : S.Value}:
  match order b:
    case LT{} True{}:
      {==}
    case LT{} False{}:
      {==}
    case EQ{} _:
      {==}
    case GT{} _:
      {==}

def combined(+order: Cmp, +a: Bool, +b: Bool, +i: Nat, +v: S.Value) ->
  {Q.load(1n,order,S.choose(S.bit(a),single(order,b,i,v),S.word(i))) ==
   C.select(False{},Cmp.is_lt(order),Bool.and(a,b),i,v) : S.Value}:
  match order a:
    case LT{} True{}:
      checked(LT{},b,i,v)
    case LT{} False{}:
      {==}
    case EQ{} _:
      {==}
    case GT{} _:
      {==}

def positive(+gate: S.Gate, +row: List<&2,Nat>, +order: Cmp, +i: Nat, +v: S.Value) ->
  {guard(gate,row,order,i,v) ==
   C.select(False{},Cmp.is_lt(order),S.follows(gate,i,row),i,v) : S.Value}:
  match gate:
    case S.Both{a,b}:
      combined(order,S.follows(a,i,row),S.follows(b,i,row),i,v)
    case S.TagIs{k,s,v0}:
      checked(order,S.follows(S.TagIs{k,s,v0},i,row),i,v)
    case S.BitSet{k,b}:
      checked(order,S.follows(S.BitSet{k,b},i,row),i,v)
    case S.Nonnegative{k,s}:
      checked(order,S.follows(S.Nonnegative{k,s},i,row),i,v)
    case S.Different{k,s}:
      checked(order,S.follows(S.Different{k,s},i,row),i,v)
    case S.AboveZero{}:
      checked(order,S.follows(S.AboveZero{},i,row),i,v)

def decide(skip: Bool, sign: Cmp, +gate: S.Gate, +row: List<&2,Nat>, +order: Cmp, +i: Nat, +v: S.Value) ->
  {S.choose(S.bit(enabled(skip,sign)),guard(gate,row,order,i,v),S.word(i)) ==
   C.select(sentinel(skip,sign),Cmp.is_lt(order),S.follows(gate,i,row),i,v) : S.Value}:
  match skip sign:
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      positive(gate,row,order,i,v)
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      positive(gate,row,order,i,v)
    case False{} GT{}:
      positive(gate,row,order,i,v)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {one(xs,i,v) == P.spec(1n+n,xs,i) : S.Value}:
  %Equal.sym(S.Value,v,P.spec(n,xs,P.next(xs,i)),ih) :
    {one(xs,i,_) == P.spec(1n+n,xs,i) : S.Value}
  decide(skip_zero(A.gate()),Z.compare(i,0n),S.row_gate(A.gate()),S.row_at(xs,i),Nat.cmp(i,S.rows(xs)),i,P.spec(n,xs,P.next(xs,i)))

def simulate(n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
             +i: Nat, +ls: W.Locals) ->
  {run(n,xs,p,d,h,m,i,ls) == P.spec(1n+n,xs,i) : S.Value}:
  match n:
    case 0n:
      %advance(0n,xs,i,S.Fault{},{==}) : {run(0n,xs,p,d,h,m,i,ls) == _ : S.Value}
      stop(xs,p,d,h,m,i,ls)
    case 1n+ +k:
      +j = P.next(xs,i)
      +next = registers(xs,p,d,h,i,ls)
      %advance(1n+k,xs,i,run(k,xs,p,d,h,m,j,next),
          simulate(k,xs,p,d,h,m,j,next)) :
        {run(1n+k,xs,p,d,h,m,i,ls) == _ : S.Value}
      step(k,xs,p,d,h,m,i,ls)

def execute(~rule: P.StepRule(), +xs: List<&2,List<&2,Nat>>, +a: Nat,
            +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.walk(Target.code(),layout(xs,a,p,d,h),m,xs) ==
   G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m}) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +value = W.walk(Target.code(),layout(xs,a,p,d,h),m,xs)
  %Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m}),P.state(n,xs,a,a),
      P.source(xs,a,S.Modulo{m})) : {value == _ : S.Value}
  %Equal.sym(S.Value,P.state(n,xs,a,a),P.spec(n,xs,a),P.connect(~rule,n,xs,a,a)) :
    {value == _ : S.Value}
  %simulate(S.rows(xs),xs,p,d,h,m,a,start(xs,a,p,d,h)) : {value == _ : S.Value}
  enter(xs,a,p,d,h,m)
