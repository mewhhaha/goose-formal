import Base
import ./Backedge.bend as Edge
import ./Capture.bend as T
import ./Goose.bend as G
import ./Iteration.bend as I
import ./Model.bend as Model
import ./NodeWalk.bend as P
import ./PROOF.bend as U
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

# The loop exits either to the sentinel or directly to the shared epilogue.
def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  sentinel = Bool.pick(W.Instr,U.symbol_column(),W.Boundary64{True{},1n},W.Const64{0n})
  no : W.Code = W.Step{sentinel,W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

def start(xs: List<&2,List<&2,Nat>>, +a: Nat, p: Nat, d: Nat, h: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{a},W.SetAt{5n,W.Saved{},Target.inputs(xs,a,p,d,h)}}

def ready(xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  record = W.get(Target.inputs(xs,0n,p,d,h),0n)
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,record,ls}}}}}}}}}

def run(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, +m: Nat,
        i: Nat, ls: W.Locals) -> S.Value:
  finish(I.run(n,ops(),ready(xs,p,d,h,i,ls),m),limit,m)

def enter(+k: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,1n+k) ==
   run(1n+k,k,xs,p,d,h,m,a,start(xs,a,p,d,h)) : S.Value}:
  +ls = ready(xs,p,d,h,a,start(xs,a,p,d,h))
  +limit : Nat = 1n+k
  %I.ended_with(I.run(k,ops(),ls,m),m,limit) :
    {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,1n+k) == finish(_,limit,m) : S.Value}
  {==}

# Register 6 first caches the header and then the address of the
# selected immutable row. Register 4 holds the packed table.
def registers(+xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  tail = Bool.pick(W.Slot,U.symbol_column(),W.Column{52n,11n,W.Dword{},W.Unknown{}},W.Unknown{})
  +cols : W.Slot = W.Column{16n,2n,W.Dword{},W.Column{36n,7n,W.Dword{},tail}}
  +rows : W.Slot = W.Rows{d,64n,cols,xs}
  addr : W.Slot = W.Record{Nat.add(d,Nat.mul(i,64n)),0n,W.RowData{64n,W.project(cols,S.row_at(xs,i))}}
  W.SetAt{3n,W.Long{P.next(xs,i)},W.SetAt{6n,addr,W.SetAt{4n,rows,
    W.SetAt{6n,W.Header{h,rows},ready(xs,p,d,h,i,ls)}}}}

# The two body checks cover exhaustion and one more taken back edge.
def Initial() -> Type:
  @+limit:Nat -> @+xs:List<&2,List<&2,Nat>> -> @+p:Nat -> @+d:Nat -> @+h:Nat ->
  @+m:Nat -> @+i:Nat -> @+ls:W.Locals ->
  {run(limit,0n,xs,p,d,h,m,i,ls) == P.spec(1n,xs,i) : S.Value}

def Repeat() -> Type:
  @+limit:Nat -> @+n:Nat -> @+xs:List<&2,List<&2,Nat>> -> @+p:Nat -> @+d:Nat -> @+h:Nat ->
  @+m:Nat -> @+i:Nat -> @+ls:W.Locals ->
  {run(limit,n,xs,p,d,h,m,P.next(xs,i),registers(xs,p,d,h,i,ls)) == P.spec(1n+n,xs,P.next(xs,i)) : S.Value} ->
  {run(limit,1n+n,xs,p,d,h,m,i,ls) == P.spec(2n+n,xs,i) : S.Value}

def simulate(~first: Initial(), ~again: Repeat(), +limit: Nat, n: Nat,
             +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
             +i: Nat, +ls: W.Locals) ->
  {run(limit,n,xs,p,d,h,m,i,ls) == P.spec(1n+n,xs,i) : S.Value}:
  match n:
    case 0n: first(limit,xs,p,d,h,m,i,ls)
    case 1n++k:
      again(limit,k,xs,p,d,h,m,i,ls,
        simulate(~first,~again,limit,k,xs,p,d,h,m,P.next(xs,i),registers(xs,p,d,h,i,ls)))

# Run the encoded instructions with an arbitrary loop budget. Even
# zero visits must agree with the source model, including failures.
def budget(~first: Initial(), ~again: Repeat(), n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat,
           +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,n) == P.spec(n,xs,a) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %simulate(~first,~again,1n+k,k,xs,p,d,h,m,a,start(xs,a,p,d,h)) :
        {W.run_with(Target.code(),Target.inputs(xs,a,p,d,h),m,1n+k) == _ : S.Value}
      enter(k,xs,a,p,d,h,m)


def execute(~first: Initial(), ~again: Repeat(), +xs: List<&2,List<&2,Nat>>, +a: Nat,
            +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.walk(Target.code(),Target.inputs(xs,a,p,d,h),m,xs) ==
   G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m}) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +v = W.walk(Target.code(),Target.inputs(xs,a,p,d,h),m,xs)
  %Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a),S.Modulo{m}),Model.run(xs,a),
      P.source(xs,a,S.Modulo{m})) : {v == _ : S.Value}
  %Equal.sym(S.Value,Model.run(xs,a),P.spec(n,xs,a),P.connect(~U.step,n,xs,a,a)) : {v == _ : S.Value}
  budget(~first,~again,n,xs,a,p,d,h,m)
