import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./Iteration.bend as I
import ./LAWS.bend as A
import ./PathSource.bend as P
import ./PathBound.bend as D
import ./Model.bend as Model
import ./PathBranch.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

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

def run(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, +m: Nat,
        i: Nat, ls: W.Locals) -> S.Value:
  B.finish(I.run(n,B.ops(),ready(xs,p,d,h,i,ls),m),limit,m)

def enter(+k: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_with(Target.code(),layout(xs,a,p,d,h),m,1n+k) ==
   run(1n+k,k,xs,p,d,h,m,a,start(xs,a,p,d,h)) : S.Value}:
  +ls = ready(xs,p,d,h,a,start(xs,a,p,d,h))
  +limit : Nat = 1n+k
  %I.ended_with(I.run(k,B.ops(),ls,m),m,limit) :
    {W.run_with(Target.code(),layout(xs,a,p,d,h),m,1n+k) == B.finish(_,limit,m) : S.Value}
  {==}

def skip_zero(g: S.Gate) -> Bool:
  match g:
    case S.Both{S.AboveZero{},rest}:
      True{}
    case _:
      False{}

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, again: S.Value) -> S.Value:
  S.choose(S.bit(B.enabled(skip_zero(A.gate()),Z.compare(i,0n))),
    B.guard(S.row_gate(A.gate()),S.row_at(xs,i),Nat.cmp(i,S.rows(xs)),i,again),S.word(i))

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

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {run(limit,0n,xs,p,d,h,m,i,ls) == one(xs,i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
         +i: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,xs,p,d,h,m,i,ls) ==
    one(xs,i,run(limit,n,xs,p,d,h,m,P.next(xs,i),registers(xs,p,d,h,i,ls))) : S.Value}:
  {==}

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {one(xs,i,v) == P.spec(1n+n,xs,i) : S.Value}:
  %Equal.sym(S.Value,v,P.spec(n,xs,P.next(xs,i)),ih) :
    {one(xs,i,_) == P.spec(1n+n,xs,i) : S.Value}
  B.decide(skip_zero(A.gate()),Z.compare(i,0n),S.row_gate(A.gate()),S.row_at(xs,i),Nat.cmp(i,S.rows(xs)),i,P.spec(n,xs,P.next(xs,i)))

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
             +i: Nat, +ls: W.Locals) ->
  {run(limit,n,xs,p,d,h,m,i,ls) == P.spec(1n+n,xs,i) : S.Value}:
  match n:
    case 0n:
      %advance(0n,xs,i,S.Fault{},{==}) : {run(limit,0n,xs,p,d,h,m,i,ls) == _ : S.Value}
      stop(limit,xs,p,d,h,m,i,ls)
    case 1n+ +k:
      +j = P.next(xs,i)
      +next = registers(xs,p,d,h,i,ls)
      %advance(1n+k,xs,i,run(limit,k,xs,p,d,h,m,j,next),
          simulate(limit,k,xs,p,d,h,m,j,next)) :
        {run(limit,1n+k,xs,p,d,h,m,i,ls) == _ : S.Value}
      step(limit,k,xs,p,d,h,m,i,ls)

# Run the encoded instructions with an arbitrary loop budget. Even
# zero visits must agree with the source model, including failures.
def budget(n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat,
           +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_with(Target.code(),layout(xs,a,p,d,h),m,n) == P.spec(n,xs,a) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %simulate(1n+k,k,xs,p,d,h,m,a,start(xs,a,p,d,h)) :
        {W.run_with(Target.code(),layout(xs,a,p,d,h),m,1n+k) == _ : S.Value}
      enter(k,xs,a,p,d,h,m)

def cutoff(~rule: P.StepRule(), +n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat,
           +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  D.Cutoff(S.rows(xs),n,W.run_with(Target.code(),layout(xs,a,p,d,h),m,n),Model.run(xs,a)):
  +v = W.run_with(Target.code(),layout(xs,a,p,d,h),m,n)
  +limit : Nat = 1n+S.rows(xs)
  D.transfer(S.rows(xs),n,v,Model.run(xs,a),P.spec(n,xs,a),P.spec(limit,xs,a),
    budget(n,xs,a,p,d,h,m),P.connect(~rule,limit,xs,a,a),D.cutoff(n,xs,A.key(),A.narrow(),A.gate(),a))

def execute(~rule: P.StepRule(), +xs: List<&2,List<&2,Nat>>, +a: Nat,
            +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.walk(Target.code(),layout(xs,a,p,d,h),m,xs) ==
   G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m}) : S.Value}:
  +value = W.walk(Target.code(),layout(xs,a,p,d,h),m,xs)
  %Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m}),Model.run(xs,a),
      P.source(xs,a,S.Modulo{m})) : {value == _ : S.Value}
  D.answer(value,Model.run(xs,a),S.rows(xs),cutoff(~rule,1n+S.rows(xs),xs,a,p,d,h,m))
