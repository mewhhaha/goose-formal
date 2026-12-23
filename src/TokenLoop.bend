import Base
import ./Bounds.bend as A
import ./Iteration.bend as I
import ./Refine.bend as R
import ./SelectedFlow.bend as P
import ./Sequence.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Window.bend as V
import ./WindowMachine.bend as M

# The register allocation is a proof parameter. Every instantiation must
# agree with all instructions in the independently quoted caller.
type Site is Data:
  Source{}
  SourceNext{}
  SourceThird{}
  SourceLast{}
  Assert{}
  Parser{}
  ParserNext{}
  ParserThird{}
  ParserFourth{}
  ParserLast{}

# An inlined token comparison can run over a copied node. Keep the
# original program tail and all snapshotted fields in the proof.
type Allocation is Data:
  Flat{site: Site}
  FirstTag{rest: W.Slot, row: W.Slot}
  NextTag{rest: W.Slot, row: W.Slot}
  LastTag{rest: W.Slot, row: W.Slot}
  Edited{rest: W.Slot, fields: W.Slot, steps: Nat, head: W.Slot, table: W.Slot, node: W.Slot}

def state(r: Allocation) -> W.State:
  match r:
    case Flat{site}: W.Plain{W.Saved{}}
    case FirstTag{rest,row}: W.Copying{W.Saved{},64n,row}
    case NextTag{rest,row}: W.Copying{W.Saved{},64n,row}
    case LastTag{rest,row}: W.Copying{W.Saved{},64n,row}
    case Edited{rest,fields,steps,head,table,node}: W.Editing{W.Saved{},fields}

def budget(r: Allocation) -> Nat:
  match r:
    case Flat{site}: W.scratch()
    case Edited{rest,fields,steps,head,table,node}: W.scratch()
    case _: 64n

# The caller's own loops may need a larger bound than its tests.
def depth(r: Allocation) -> Nat:
  match r:
    case Edited{rest,fields,steps,head,table,node}: steps
    case _: 10n

def exec(+r: Allocation, code: W.Code, f: W.Flow, m: Nat) -> W.Flow:
  W.limited_in(code,f,m,depth(r),budget(r))

def extra(r: Allocation) -> W.Slot:
  match r:
    case Flat{site}: W.Unknown{}
    case FirstTag{rest,row}: rest
    case NextTag{rest,row}: rest
    case LastTag{rest,row}: rest
    case Edited{rest,fields,steps,head,table,node}: rest

def sp(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 15n
    case Flat{SourceNext{}}: 15n
    case Flat{SourceThird{}}: 15n
    case Flat{SourceLast{}}: 15n
    case Flat{Assert{}}: 6n
    case Flat{Parser{}}: 18n
    case Flat{ParserNext{}}: 18n
    case Flat{ParserThird{}}: 18n
    case Flat{ParserFourth{}}: 18n
    case Flat{ParserLast{}}: 18n
    case FirstTag{rest,row}: 19n
    case NextTag{rest,row}: 19n
    case LastTag{rest,row}: 19n
    case Edited{rest,fields,steps,head,table,node}: 2n

def program(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 16n
    case Flat{SourceNext{}}: 3n
    case Flat{SourceThird{}}: 3n
    case Flat{SourceLast{}}: 3n
    case Flat{Assert{}}: 7n
    case Flat{Parser{}}: 19n
    case Flat{ParserNext{}}: 3n
    case Flat{ParserThird{}}: 3n
    case Flat{ParserFourth{}}: 3n
    case Flat{ParserLast{}}: 3n
    case FirstTag{rest,row}: 21n
    case NextTag{rest,row}: 9n
    case LastTag{rest,row}: 9n
    case Edited{rest,fields,steps,head,table,node}: 8n

def outer(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 17n
    case Flat{SourceNext{}}: 4n
    case Flat{SourceThird{}}: 4n
    case Flat{SourceLast{}}: 4n
    case Flat{Assert{}}: 8n
    case Flat{Parser{}}: 20n
    case Flat{ParserNext{}}: 4n
    case Flat{ParserThird{}}: 4n
    case Flat{ParserFourth{}}: 4n
    case Flat{ParserLast{}}: 4n
    case FirstTag{rest,row}: 22n
    case NextTag{rest,row}: 10n
    case LastTag{rest,row}: 10n
    case Edited{rest,fields,steps,head,table,node}: 9n

def scratch(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 18n
    case Flat{SourceNext{}}: 5n
    case Flat{SourceThird{}}: 5n
    case Flat{SourceLast{}}: 5n
    case Flat{Assert{}}: 9n
    case Flat{Parser{}}: 21n
    case Flat{ParserNext{}}: 5n
    case Flat{ParserThird{}}: 5n
    case Flat{ParserFourth{}}: 5n
    case Flat{ParserLast{}}: 5n
    case FirstTag{rest,row}: 23n
    case NextTag{rest,row}: 11n
    case LastTag{rest,row}: 11n
    case Edited{rest,fields,steps,head,table,node}: 10n

def temp(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 19n
    case Flat{SourceNext{}}: 16n
    case Flat{SourceThird{}}: 6n
    case Flat{SourceLast{}}: 6n
    case Flat{Assert{}}: 10n
    case Flat{Parser{}}: 22n
    case Flat{ParserNext{}}: 19n
    case Flat{ParserThird{}}: 6n
    case Flat{ParserFourth{}}: 6n
    case Flat{ParserLast{}}: 6n
    case FirstTag{rest,row}: 24n
    case NextTag{rest,row}: 21n
    case LastTag{rest,row}: 12n
    case Edited{rest,fields,steps,head,table,node}: 11n

def left(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 20n
    case Flat{SourceNext{}}: 20n
    case Flat{SourceThird{}}: 20n
    case Flat{SourceLast{}}: 20n
    case Flat{Assert{}}: 11n
    case Flat{Parser{}}: 23n
    case Flat{ParserNext{}}: 23n
    case Flat{ParserThird{}}: 23n
    case Flat{ParserFourth{}}: 23n
    case Flat{ParserLast{}}: 23n
    case FirstTag{rest,row}: 3n
    case NextTag{rest,row}: 3n
    case LastTag{rest,row}: 3n
    case Edited{rest,fields,steps,head,table,node}: 12n

def counter(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 22n
    case Flat{SourceNext{}}: 22n
    case Flat{SourceThird{}}: 22n
    case Flat{SourceLast{}}: 22n
    case Flat{Assert{}}: 14n
    case Flat{Parser{}}: 25n
    case Flat{ParserNext{}}: 25n
    case Flat{ParserThird{}}: 25n
    case Flat{ParserFourth{}}: 25n
    case Flat{ParserLast{}}: 25n
    case FirstTag{rest,row}: 5n
    case NextTag{rest,row}: 5n
    case LastTag{rest,row}: 5n
    case Edited{rest,fields,steps,head,table,node}: 14n

def out(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 3n
    case Flat{SourceNext{}}: 6n
    case Flat{SourceThird{}}: 9n
    case Flat{SourceLast{}}: 12n
    case Flat{Assert{}}: 3n
    case Flat{Parser{}}: 3n
    case Flat{ParserNext{}}: 6n
    case Flat{ParserThird{}}: 9n
    case Flat{ParserFourth{}}: 12n
    case Flat{ParserLast{}}: 15n
    case FirstTag{rest,row}: 9n
    case NextTag{rest,row}: 12n
    case LastTag{rest,row}: 15n
    case Edited{rest,fields,steps,head,table,node}: 5n

def empty(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 4n
    case Flat{SourceNext{}}: 7n
    case Flat{SourceThird{}}: 10n
    case Flat{SourceLast{}}: 13n
    case Flat{Assert{}}: 4n
    case Flat{Parser{}}: 4n
    case Flat{ParserNext{}}: 7n
    case Flat{ParserThird{}}: 10n
    case Flat{ParserFourth{}}: 13n
    case Flat{ParserLast{}}: 16n
    case FirstTag{rest,row}: 10n
    case NextTag{rest,row}: 13n
    case LastTag{rest,row}: 16n
    case Edited{rest,fields,steps,head,table,node}: 6n

def inner(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 4n
    case Flat{SourceNext{}}: 3n
    case Flat{SourceThird{}}: 3n
    case Flat{SourceLast{}}: 3n
    case Flat{Assert{}}: 4n
    case Flat{Parser{}}: 4n
    case Flat{ParserNext{}}: 3n
    case Flat{ParserThird{}}: 3n
    case Flat{ParserFourth{}}: 3n
    case Flat{ParserLast{}}: 3n
    case FirstTag{rest,row}: 10n
    case NextTag{rest,row}: 9n
    case LastTag{rest,row}: 9n
    case Edited{rest,fields,steps,head,table,node}: 6n

def base(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 16n
    case Flat{SourceNext{}}: 5n
    case Flat{SourceThird{}}: 5n
    case Flat{SourceLast{}}: 5n
    case Flat{Assert{}}: 7n
    case Flat{Parser{}}: 19n
    case Flat{ParserNext{}}: 5n
    case Flat{ParserThird{}}: 5n
    case Flat{ParserFourth{}}: 5n
    case Flat{ParserLast{}}: 5n
    case FirstTag{rest,row}: 21n
    case NextTag{rest,row}: 11n
    case LastTag{rest,row}: 11n
    case Edited{rest,fields,steps,head,table,node}: 8n

def byte(r: Allocation) -> Nat:
  match r:
    case Flat{Source{}}: 18n
    case Flat{SourceNext{}}: 7n
    case Flat{SourceThird{}}: 6n
    case Flat{SourceLast{}}: 6n
    case Flat{Assert{}}: 9n
    case Flat{Parser{}}: 21n
    case Flat{ParserNext{}}: 7n
    case Flat{ParserThird{}}: 6n
    case Flat{ParserFourth{}}: 6n
    case Flat{ParserLast{}}: 6n
    case FirstTag{rest,row}: 23n
    case NextTag{rest,row}: 13n
    case LastTag{rest,row}: 12n
    case Edited{rest,fields,steps,head,table,node}: 10n

def right(r: Allocation) -> Nat:
  1n+left(r)

def result(r: Allocation) -> Nat:
  2n+out(r)

def limit(r: Allocation) -> Nat:
  1n+counter(r)

def set(+r: Allocation, op: W.Instr, depth: Nat) -> W.Code:
  W.Step{op,W.Step{W.Set{result(r)},W.Step{W.Get{inner(r)},
  W.Step{W.RestoreAliases{},W.Step{W.Br{depth},W.End{}}}}}}

def resolve(tail: W.Code) -> W.Code:
  W.Step{W.True32{},W.Call{W.Groups{125n,23n},2n,Target.callee3069(),W.Step{W.Load8{},tail}}}

def compare(+r: Allocation) -> W.Code:
  W.Step{W.Get{byte(r)},W.Step{W.Get{right(r)},W.Step{W.Wrap64{},
  W.Step{W.Get{left(r)},W.Step{W.Wrap64{},W.Step{W.Add32{},
  resolve(W.Step{W.Eq32{},W.Step{W.BrIf{0n},set(r,W.False32{},4n)}})
  }}}}}}

def increment(+r: Allocation) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Const64{1n},W.Step{W.Add64{},
  W.Step{W.Set{counter(r)},W.Step{W.Br{0n},W.End{}}}}}}

def loads(+r: Allocation) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Wrap64{},
  W.Step{W.True32{},W.Step{W.Mul32{},W.Step{W.Add32{},
  resolve(W.Step{W.Mask32{},W.Step{W.And32{},W.Step{W.Set{byte(r)},
    W.Step{W.Get{counter(r)},W.Step{W.Set{left(r)},
    W.Block{W.Block{compare(r),W.End{}},increment(r)}}}}}})
  }}}}}

def ops(+r: Allocation) -> W.Code:
  W.Step{W.Get{counter(r)},W.Step{W.Get{limit(r)},W.Step{W.Ge64{},W.Step{W.BrIf{1n},
  W.Step{W.Get{base(r)},loads(r)}}}}}

def check_length(+r: Allocation) -> W.Code:
  W.Step{W.Get{left(r)},W.Step{W.Count64{},W.Step{W.Shr64{},
  W.Step{W.Get{right(r)},W.Step{W.Count64{},W.Step{W.Shr64{},
  W.Step{W.Eq64{},W.Step{W.BrIf{0n},set(r,W.False32{},1n)}}}}}}}}

def loop(+r: Allocation) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Set{counter(r)},W.Step{W.Get{left(r)},
  W.Step{W.Count64{},W.Step{W.Shr64{},W.Step{W.Set{limit(r)},
  W.Step{W.Get{left(r)},W.Step{W.Wrap64{},W.Step{W.Set{base(r)},
  W.Block{W.Loop{ops(r),W.End{}},set(r,W.True32{},0n)}
  }}}}}}}}}

def block(+r: Allocation) -> W.Code:
  W.Block{check_length(r),loop(r)}

# At each backedge the Wasm machine refreshes the prefix through
# the bound. Only the live registers have prescribed values here.
def live(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, +j: Nat) -> W.Slot:
  Bool.pick(W.Slot,Nat.is_eq(j,limit(r)),W.Length{V.size(a)},
  Bool.pick(W.Slot,Nat.is_eq(j,counter(r)),W.Index{i,V.size(a)},
  Bool.pick(W.Slot,Nat.is_eq(j,right(r)),I.packed(M.right(c),ys),
  Bool.pick(W.Slot,Nat.is_eq(j,base(r)),M.base(M.left(c),a),
  Bool.pick(W.Slot,Nat.is_eq(j,inner(r)),W.Flag{False{}},W.get(ls,j))))))

def prefix(n: Nat, +r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals) -> W.Locals:
  match n:
    case 0n: ls
    case 1n+ +j:
      W.SetAt{j,live(r,a,c,ys,i,ls,j),prefix(j,r,a,c,ys,i,ls)}

def ready(+r: Allocation, a: V.Range, c: M.Context, ys: List<&2,Nat>, i: Nat, ls: W.Locals) -> W.Locals:
  prefix(W.counted_prefix(limit(r),base(r)),r,a,c,ys,i,ls)

def run(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def active(r: Allocation, ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state(r)}

def rounds(+r: Allocation, +n: Nat, ls: W.Locals, +m: Nat) -> W.Flow:
  step = W.scheduled(n,ops(r),ls,state(r),m)
  W.rounds(n,ops(r),step,m)

def attempt(+r: Allocation, a: V.Range, +c: M.Context, ys: List<&2,Nat>, i: Nat, ls: W.Locals, n: Nat) -> W.Flow:
  +m = M.policy(c)
  step = rounds(r,n,ready(r,a,c,ys,i,ls),m)
  W.leave(exec(r,set(r,W.True32{},0n),W.leave(step),m))

def changed(+r: Allocation, +a: V.Range, c: M.Context, ys: List<&2,Nat>, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{left(r),W.Index{i,V.size(a)},W.SetAt{byte(r),W.Small{M.load(a,i)},ready(r,a,c,ys,i,ls)}}

def next(+r: Allocation, +a: V.Range, c: M.Context, ys: List<&2,Nat>, +i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{counter(r),W.Index{1n+i,V.size(a)},changed(r,a,c,ys,i,ls)}

def answer(+r: Allocation, b: Bool, ls: W.Locals) -> W.Flow:
  active(r,W.SetAt{result(r),W.Flag{b},ls})

def pass(+ord: Cmp, l: Bool, t: Bool, same: Bool, yes: W.Flow, no: W.Flow, again: W.Flow) -> W.Flow:
  W.Fork{Cmp.is_ge(ord),yes,W.Fork{True{},W.Fork{l,W.Fork{True{},W.Fork{t,
    W.Fork{same,W.Fork{Cmp.is_lt(ord),again,W.Trap{}},no},W.Trap{}},W.Trap{}},W.Trap{}},W.Trap{}}}

def one(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, rest: W.Flow) -> W.Flow:
  +b = V.whole(ys)
  pass(Nat.cmp(i,V.size(a)),M.physical(a,i),M.physical(b,i),Nat.is_eq(M.load(a,i),M.load(b,i)),
    answer(r,True{},ready(r,a,c,ys,i,ls)),answer(r,False{},changed(r,a,c,ys,i,ls)),rest)

def zero(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals) ->
  {attempt(r,a,c,ys,i,ls,0n) == one(r,a,c,ys,i,ls,W.Trap{}) : W.Flow}:
  match r:
    case Flat{Source{}}: {==}
    case Flat{SourceNext{}}: {==}
    case Flat{SourceThird{}}: {==}
    case Flat{SourceLast{}}: {==}
    case Flat{Assert{}}: {==}
    case Flat{Parser{}}: {==}
    case Flat{ParserNext{}}: {==}
    case Flat{ParserThird{}}: {==}
    case Flat{ParserFourth{}}: {==}
    case Flat{ParserLast{}}: {==}
    case FirstTag{rest,row}: {==}
    case NextTag{rest,row}: {==}
    case LastTag{rest,row}: {==}
    case Edited{rest,fields,steps,head,table,node}: {==}

def step(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, +n: Nat) ->
  {attempt(r,a,c,ys,i,ls,1n+n) == one(r,a,c,ys,i,ls,attempt(r,a,c,ys,1n+i,next(r,a,c,ys,i,ls),n)) : W.Flow}:
  match r:
    case Flat{Source{}}: {==}
    case Flat{SourceNext{}}: {==}
    case Flat{SourceThird{}}: {==}
    case Flat{SourceLast{}}: {==}
    case Flat{Assert{}}: {==}
    case Flat{Parser{}}: {==}
    case Flat{ParserNext{}}: {==}
    case Flat{ParserThird{}}: {==}
    case Flat{ParserFourth{}}: {==}
    case Flat{ParserLast{}}: {==}
    case FirstTag{rest,row}: {==}
    case NextTag{rest,row}: {==}
    case LastTag{rest,row}: {==}
    case Edited{rest,fields,steps,head,table,node}: {==}

# Only these locals and the static image are observable by the suffix.
def live_frame(r: Allocation, +ls: W.Locals, prev: W.Locals) -> W.Locals:
  match r:
    case Flat{site}: prev
    # Local 3 is the node. Key 3 already names the saved alias flag.
    case Edited{rest,fields,steps,head,table,node}: W.SetAt{40n,W.get(ls,3n),prev}
    case _: W.SetAt{20n,W.get(ls,20n),W.SetAt{18n,W.get(ls,18n),prev}}

def preserved(sp: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.get(ls,sp),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),W.shared(ls)}}}

def expected(+ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Saved{},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),W.shared(ls)}}}

def retain(+r: Allocation, +ls: W.Locals) -> W.Locals:
  live_frame(r,ls,preserved(sp(r),ls))

# Local 2 holds the output record there, not a saved stack pointer.
def base_frame(r: Allocation, +ls: W.Locals) -> W.Locals:
  match r:
    case Edited{rest,fields,steps,head,table,node}: W.SetAt{40n,W.get(ls,3n),preserved(2n,ls)}
    case Flat{site}: expected(ls)
    case other: live_frame(other,ls,expected(ls))

def frame(+r: Allocation, +ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.get(ls,outer(r)),retain(r,ls)}

def kept(r: Allocation, c: M.Context) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},base_frame(r,M.saved(c))}

def Frame(+r: Allocation, +c: M.Context, ls: W.Locals) -> Type:
  {frame(r,ls) == kept(r,c) : W.Locals}

def Found(+r: Allocation, c: M.Context, b: Bool, f: W.Flow) -> Type:
  &ls: W.Locals ->
    {f == answer(r,b,ls) : W.Flow} & Frame(r,c,ls)

def stable(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals) ->
  {frame(r,ready(r,a,c,ys,i,ls)) == frame(r,ls) : W.Locals} &
  {frame(r,changed(r,a,c,ys,i,ls)) == frame(r,ls) : W.Locals} &
  {frame(r,next(r,a,c,ys,i,ls)) == frame(r,ls) : W.Locals}:
  match r:
    case Flat{Source{}}: ({==},{==},{==})
    case Flat{SourceNext{}}: ({==},{==},{==})
    case Flat{SourceThird{}}: ({==},{==},{==})
    case Flat{SourceLast{}}: ({==},{==},{==})
    case Flat{Assert{}}: ({==},{==},{==})
    case Flat{Parser{}}: ({==},{==},{==})
    case Flat{ParserNext{}}: ({==},{==},{==})
    case Flat{ParserThird{}}: ({==},{==},{==})
    case Flat{ParserFourth{}}: ({==},{==},{==})
    case Flat{ParserLast{}}: ({==},{==},{==})
    case FirstTag{rest,row}: ({==},{==},{==})
    case NextTag{rest,row}: ({==},{==},{==})
    case LastTag{rest,row}: ({==},{==},{==})
    case Edited{rest,fields,steps,head,table,node}: ({==},{==},{==})

def preserve(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
             ok: Frame(r,c,ls)) ->
  Frame(r,c,ready(r,a,c,ys,i,ls)) & Frame(r,c,changed(r,a,c,ys,i,ls)) &
  Frame(r,c,next(r,a,c,ys,i,ls)):
  %ok : {frame(r,ready(r,a,c,ys,i,ls)) == _ : W.Locals} &
        {frame(r,changed(r,a,c,ys,i,ls)) == _ : W.Locals} &
        {frame(r,next(r,a,c,ys,i,ls)) == _ : W.Locals}
  stable(r,a,c,ys,i,ls)

def stop(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
         frames: Frame(r,c,ready(r,a,c,ys,i,ls)) & Frame(r,c,changed(r,a,c,ys,i,ls)) &
                 Frame(r,c,next(r,a,c,ys,i,ls)), end: V.Live(0n,i,a)) ->
  Found(r,c,True{},P.path(attempt(r,a,c,ys,i,ls,0n))):
  (ready_ok,_,_) = frames
  +b = V.whole(ys)
  +reg = ready(r,a,c,ys,i,ls)
  %Equal.sym(W.Flow,attempt(r,a,c,ys,i,ls,0n),one(r,a,c,ys,i,ls,W.Trap{}),zero(r,a,c,ys,i,ls)) :
    Found(r,c,True{},P.path(_))
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),EQ{},M.done(i,a,end)) :
    Found(r,c,True{},P.path(pass(_,M.physical(a,i),M.physical(b,i),Nat.is_eq(M.load(a,i),M.load(b,i)),
      answer(r,True{},reg),answer(r,False{},changed(r,a,c,ys,i,ls)),W.Trap{})))
  (reg,{==},ready_ok)

def decide(+r: Allocation, +c: M.Context, +ls: W.Locals, +same: Bool, +rest: Bool, +f: W.Flow,
           ok: Frame(r,c,ls), tail: Found(r,c,rest,P.path(f))) ->
  Found(r,c,Bool.and(same,rest),P.path(W.Fork{same,W.Fork{True{},f,W.Trap{}},answer(r,False{},ls)})):
  match same:
    case True{}: tail
    case False{}: (ls,{==},ok)

def pair(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals, +n: Nat,
         +f: W.Flow, ok: Frame(r,c,changed(r,a,c,ys,i,ls)), lhs: V.Read(n,i,a), rhs: V.Read(n,i,V.whole(ys)),
         tail: V.Live(n,1n+i,a) -> V.Live(n,1n+i,V.whole(ys)) ->
           Found(r,c,V.rest(n,1n+i,a,V.whole(ys)),P.path(f))) ->
  Found(r,c,V.rest(1n+n,i,a,V.whole(ys)),P.path(one(r,a,c,ys,i,ls,f))):
  (test,l,_,u) = lhs
  (_,t,_,v) = rhs
  +b = V.whole(ys)
  +yes = answer(r,True{},ready(r,a,c,ys,i,ls))
  +no = answer(r,False{},changed(r,a,c,ys,i,ls))
  +x = M.load(a,i)
  +y = M.load(b,i)
  +q = V.rest(1n+n,i,a,b)
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),LT{},test) :
    Found(r,c,q,P.path(pass(_,M.physical(a,i),M.physical(b,i),Nat.is_eq(x,y),yes,no,f)))
  %Equal.sym(Bool,M.physical(a,i),True{},l) :
    Found(r,c,q,P.path(pass(LT{},_,M.physical(b,i),Nat.is_eq(x,y),yes,no,f)))
  %Equal.sym(Bool,M.physical(b,i),True{},t) :
    Found(r,c,q,P.path(pass(LT{},True{},_,Nat.is_eq(x,y),yes,no,f)))
  %Equal.sym(Nat,x,V.byte(a,i),M.byte(V.data(a),V.address(a,i))) :
    Found(r,c,q,P.path(W.Fork{Nat.is_eq(_,y),W.Fork{True{},f,W.Trap{}},no}))
  %Equal.sym(Nat,y,V.byte(b,i),M.byte(V.data(b),V.address(b,i))) :
    Found(r,c,q,P.path(W.Fork{Nat.is_eq(V.byte(a,i),_),W.Fork{True{},f,W.Trap{}},no}))
  decide(r,c,changed(r,a,c,ys,i,ls),Nat.is_eq(V.byte(a,i),V.byte(b,i)),V.rest(n,1n+i,a,b),f,ok,tail(u,v))

def advance(+k: Nat, +r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
            lhs: V.Live(1n+k,i,a), rhs: V.Live(1n+k,i,V.whole(ys)),
            frames: Frame(r,c,ready(r,a,c,ys,i,ls)) & Frame(r,c,changed(r,a,c,ys,i,ls)) &
                    Frame(r,c,next(r,a,c,ys,i,ls)),
            tail: Frame(r,c,next(r,a,c,ys,i,ls)) -> V.Live(k,1n+i,a) -> V.Live(k,1n+i,V.whole(ys)) ->
              Found(r,c,V.rest(k,1n+i,a,V.whole(ys)),P.path(attempt(r,a,c,ys,1n+i,next(r,a,c,ys,i,ls),k)))) ->
  Found(r,c,V.rest(1n+k,i,a,V.whole(ys)),P.path(attempt(r,a,c,ys,i,ls,1n+k))):
  (_,hit,again) = frames
  +regs = next(r,a,c,ys,i,ls)
  +f = attempt(r,a,c,ys,1n+i,regs,k)
  %Equal.sym(W.Flow,attempt(r,a,c,ys,i,ls,1n+k),one(r,a,c,ys,i,ls,f),step(r,a,c,ys,i,ls,k)) :
    Found(r,c,V.rest(1n+k,i,a,V.whole(ys)),P.path(_))
  pair(r,a,c,ys,i,ls,k,f,hit,V.read(k,i,a,lhs),V.read(k,i,V.whole(ys),rhs),
    tail(again))

def walk(n: Nat, +r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +i: Nat, +ls: W.Locals,
         ok: Frame(r,c,ls), lhs: V.Live(n,i,a), rhs: V.Live(n,i,V.whole(ys))) ->
  Found(r,c,V.rest(n,i,a,V.whole(ys)),P.path(attempt(r,a,c,ys,i,ls,n))):
  match n:
    case 0n: stop(r,a,c,ys,i,ls,preserve(r,a,c,ys,i,ls,ok),lhs)
    case 1n+ +k:
      advance(k,r,a,c,ys,i,ls,lhs,rhs,preserve(r,a,c,ys,i,ls,ok),
        again => p => q => walk(k,r,a,c,ys,1n+i,next(r,a,c,ys,i,ls),again,p,q))

def initial(+r: Allocation, +a: V.Range, c: M.Context, ls: W.Locals) -> W.Locals:
  W.SetAt{counter(r),W.Index{0n,V.size(a)},W.SetAt{base(r),M.base(M.left(c),a),
    W.SetAt{limit(r),W.Length{V.size(a)},W.SetAt{counter(r),W.Long{0n},ls}}}}

def initialized(+r: Allocation, +a: V.Range, +c: M.Context, +ls: W.Locals, ok: Frame(r,c,ls)) ->
  Frame(r,c,initial(r,a,c,ls)):
  match r:
    case Flat{Source{}}: ok
    case Flat{SourceNext{}}: ok
    case Flat{SourceThird{}}: ok
    case Flat{SourceLast{}}: ok
    case Flat{Assert{}}: ok
    case Flat{Parser{}}: ok
    case Flat{ParserNext{}}: ok
    case Flat{ParserThird{}}: ok
    case Flat{ParserFourth{}}: ok
    case Flat{ParserLast{}}: ok
    case FirstTag{rest,row}: ok
    case NextTag{rest,row}: ok
    case LastTag{rest,row}: ok
    case Edited{rest,fields,steps,head,table,node}: ok

def start(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals, fit: V.Valid(a),
          ok: Frame(r,c,ls), eq: {V.size(a) == V.size(V.whole(ys)) : Nat}) ->
  Found(r,c,V.same(a,V.whole(ys)),P.path(attempt(r,a,c,ys,0n,initial(r,a,c,ls),V.size(a)))):
  +b = V.whole(ys)
  +reg = initial(r,a,c,ls)
  +f = P.path(attempt(r,a,c,ys,0n,reg,V.size(a)))
  use : V.Live(V.size(b),0n,b) -> Found(r,c,V.same(a,b),f) =
    %eq : (V.Live(_,0n,b) -> Found(r,c,Q.equal(V.content(a),V.bytes(_,0n,b)),f))
    p => walk(V.size(a),r,a,c,ys,0n,reg,initialized(r,a,c,ls,ok),({==},fit),p)
  use(({==},V.valid(ys)))

def select(+r: Allocation, +c: M.Context, +ls: W.Locals, +f: W.Flow, +length: Bool, +hit: Bool,
           aligned: A.Truth(hit) -> A.Truth(length), short: Frame(r,c,ls),
           body: A.Truth(length) -> Found(r,c,hit,P.path(f))) ->
  Found(r,c,hit,P.path(W.Fork{length,f,answer(r,False{},ls)})):
  match length hit:
    case True{} b: body(Unit{})
    case False{} False{}: (ls,{==},short)
    case False{} True{}:
      Empty.absurd(Found(r,c,True{},answer(r,False{},ls)),aligned(Unit{}))

def choice(+r: Allocation, a: V.Range, ys: List<&2,Nat>, ls: W.Locals, f: W.Flow) -> W.Flow:
  W.Fork{Nat.is_eq(V.size(a),S.count(ys)),f,answer(r,False{},ls)}

def compare_bytes(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals) -> W.Flow:
  choice(r,a,ys,ls,attempt(r,a,c,ys,0n,initial(r,a,c,ls),V.size(a)))

def split(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals,
            fit: V.Valid(a), ok: Frame(r,c,ls) & Frame(r,c,ls)) ->
  Found(r,c,V.same(a,V.whole(ys)),P.path(compare_bytes(r,a,c,ys,ls))):
  (short,body) = ok
  +b = V.whole(ys)
  +n = V.size(a)
  +k = V.size(b)
  +f = attempt(r,a,c,ys,0n,initial(r,a,c,ls),n)
  select(r,c,ls,f,Nat.is_eq(n,k),V.same(a,b),u => V.aligned(a,b,u),short,
    q => start(r,a,c,ys,ls,fit,body,Q.identical(n,k,q)))

def checked(+r: Allocation, +a: V.Range, +c: M.Context, +ys: List<&2,Nat>, +ls: W.Locals,
            fit: V.Valid(a), ok: Frame(r,c,ls)) ->
  Found(r,c,V.same(a,V.whole(ys)),P.path(compare_bytes(r,a,c,ys,ls))):
  split(r,a,c,ys,ls,fit,R.duplicate(W.Locals,frame(r,ls),kept(r,c),ok))
