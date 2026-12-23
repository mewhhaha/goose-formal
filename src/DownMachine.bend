import Base
import ./Target.bend as T
import ./Backedge.bend as Edge
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./Sequence.bend as Q
import ./RowBranch.bend as J
import ./DownSweep.bend as DS
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow

# The search itself, or the search called by a guard in the same record.
def code(target: W.Code) -> W.Code:
  match target:
    case W.Step{W.ReadSP{},t}: W.Step{W.ReadSP{},t}
    case W.Call{_,_,W.Step{W.ReadSP{},b},_}: W.Step{W.ReadSP{},b}
    case W.Call{_,_,_,t}: code(t)
    case W.Block{b,_}: code(b)
    case W.Step{_,t}: code(t)
    case _: W.End{}

def ops() -> W.Code:
  Edge.body(code(T.code()))

def program(xs: List<&2,List<&2,Nat>>,n: Nat,+ptrs: Mem.Pointers) -> W.Slot:
  data : W.Slot = W.Rows{Mem.first(ptrs),8n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}
  W.Record{Mem.base(ptrs),0n,W.Cell{4n,W.Header{Mem.header(ptrs),data},W.Cell{60n,W.Long{n},W.Unknown{}}}}

def ready(r: W.Slot,x: Nat,i: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
        W.SetAt{5n,W.Long{i},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Saved{},
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}

def advance(+r: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{DS.previous(i)},W.SetAt{6n,Mem.payload(r),W.SetAt{4n,Mem.head(r),ls}}}

def finish(+total: Nat,f: W.Flow,+m: Nat) -> S.Value:
  miss = W.limited(Flow.miss(2n,W.False32{}),W.leave(f),m,total)
  exit : W.Code = W.Step{W.Get{3n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(exit,W.leave(miss),m,total))

def attempt(k: Nat,+xs: List<&2,List<&2,Nat>>,n: Nat,x: Nat,i: Nat,
            ptrs: Mem.Pointers,ls: W.Locals,+m: Nat) -> S.Value:
  r = program(xs,n,ptrs)
  finish(1n+S.rows(xs),I.run(k,ops(),ready(r,x,i,ls),m),m)

def after(k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+x: Nat,+i: Nat,
          +ptrs: Mem.Pointers,ls: W.Locals,m: Nat) -> S.Value:
  +r = program(xs,n,ptrs)
  attempt(k,xs,n,x,DS.previous(i),ptrs,advance(r,i,ready(r,x,i,ls)),m)

def probes(+order: Cmp,equal: Bool,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Bool.not(equal)),tail,S.bit(True{})),S.Fault{}))

def branch(+xs: List<&2,List<&2,Nat>>,x: Nat,+i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(DS.negative(i)),S.bit(False{}),
    probes(Nat.cmp(i,S.rows(xs)),Nat.is_eq(DS.field(xs,i),x),tail))

def stop(+xs: List<&2,List<&2,Nat>>,+n: Nat,+x: Nat,+i: Nat,
         +ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {attempt(0n,xs,n,x,i,ptrs,ls,m) == branch(xs,x,i,S.Fault{}) : S.Value}:
  {==}

def step(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+x: Nat,+i: Nat,
         +ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {attempt(1n+k,xs,n,x,i,ptrs,ls,m) == branch(xs,x,i,after(k,xs,n,x,i,ptrs,ls,m)) : S.Value}:
  {==}

def loads(+order: Cmp,+v: Nat,+x: Nat,+tail: S.Value) ->
  {probes(order,Nat.is_eq(v,x),tail) ==
   S.choose(S.binary(S.Eq{},S.Exact{},S.within(Cmp.is_lt(order),S.word(v)),S.word(x)),S.bit(True{}),tail) : S.Value}:
  match order:
    case LT{}: Q.reverse(Nat.is_eq(v,x),S.bit(True{}),tail)
    case EQ{}: {==}
    case GT{}: {==}

def agree(+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+tail: S.Value,+m: Nat) ->
  {branch(xs,x,i,tail) == DS.turn(S.table(xs),S.word(x),S.word(i),S.Modulo{m},tail) : S.Value}:
  +order = Nat.cmp(i,S.rows(xs))
  +hit = Nat.is_eq(DS.field(xs,i),x)
  +body = probes(order,hit,tail)
  +c = Z.compare(i,0n)
  %loads(order,DS.field(xs,i),x,tail) :
    {branch(xs,x,i,tail) == S.choose(S.bit(Cmp.is_ge(c)),_,S.bit(False{})) : S.Value}
  Equal.sym(S.Value,S.choose(S.bit(Cmp.is_ge(c)),body,S.bit(False{})),branch(xs,x,i,tail),
    J.sign(c,body,S.bit(False{})))

def walk(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+x: Nat,+i: Nat,
         +ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {attempt(k,xs,n,x,i,ptrs,ls,m) == DS.scan(1n+k,xs,x,i,S.Modulo{m}) : S.Value}:
  match k:
    case 0n:
      %agree(xs,x,i,S.Fault{},m) : {attempt(0n,xs,n,x,i,ptrs,ls,m) == _ : S.Value}
      stop(xs,n,x,i,ptrs,ls,m)
    case 1n+ +j:
      +r = program(xs,n,ptrs)
      next = advance(r,i,ready(r,x,i,ls))
      ih = walk(j,xs,n,x,DS.previous(i),ptrs,next,m)
      +tail = after(j,xs,n,x,i,ptrs,ls,m)
      %ih : {attempt(1n+j,xs,n,x,i,ptrs,ls,m) ==
             DS.turn(S.table(xs),S.word(x),S.word(i),S.Modulo{m},_) : S.Value}
      %agree(xs,x,i,tail,m) :
        {attempt(1n+j,xs,n,x,i,ptrs,ls,m) == _ : S.Value}
      step(j,xs,n,x,i,ptrs,ls,m)
