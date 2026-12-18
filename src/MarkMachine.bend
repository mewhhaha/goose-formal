import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./Sequence.bend as Q
import ./RowBranch.bend as J
import ./DownSweep.bend as DS
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow

import ./LAWS.bend as L
import ./LastMark.bend as D
import ./Bits.bend as B

def program(xs: List<&2,List<&2,Nat>>,r: Nat,ptr: Nat) -> W.Slot:
  mark : W.Slot = W.Column{Nat.mul(L.column(),4n),L.column(),W.Dword{},W.Unknown{}}
  data : W.Slot = W.Rows{ptr,12n,W.Column{0n,0n,W.Dword{},mark},xs}
  W.Record{r,0n,W.Cell{4168n,W.Inline{data},W.Unknown{}}}

def ready(r: W.Slot,x: Nat,i: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Saved{},W.SetAt{5n,W.get(ls,5n),
    W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},W.SetAt{2n,W.get(ls,2n),
    W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}

def advance(+r: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{DS.previous(i)},W.SetAt{4n,Mem.payload(r),W.SetAt{7n,Mem.head(r),ls}}}

def finish(+total: Nat,f: W.Flow,+m: Nat) -> S.Value:
  miss = W.limited(Flow.miss(2n,W.Boundary64{True{},0n}),W.leave(f),m,total)
  exit : W.Code = W.Step{W.Get{6n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(exit,W.leave(miss),m,total))

def attempt(k: Nat,+xs: List<&2,List<&2,Nat>>,a: Nat,x: Nat,i: Nat,
            ptr: Nat,ls: W.Locals,+m: Nat) -> S.Value:
  r = program(xs,a,ptr)
  finish(1n+S.rows(xs),I.run(k,Flow.ops(),ready(r,x,i,ls),m),m)

def after(k: Nat,+xs: List<&2,List<&2,Nat>>,+a: Nat,+x: Nat,+i: Nat,
          +ptr: Nat,ls: W.Locals,m: Nat) -> S.Value:
  +r = program(xs,a,ptr)
  attempt(k,xs,a,x,DS.previous(i),ptr,advance(r,i,ready(r,x,i,ls)),m)

def probes(+order: Cmp,equal: Bool,hit: S.Value,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Bool.not(equal)),tail,
      S.choose(S.bit(Cmp.is_lt(order)),hit,S.Fault{})),S.Fault{}))

def branch(+xs: List<&2,List<&2,Nat>>,x: Nat,+i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(DS.negative(i)),S.Good{D.miss()},
    probes(Nat.cmp(i,S.rows(xs)),Nat.is_eq(D.field(xs,i,0n),x),S.word(D.field(xs,i,L.column())),tail))

def stop(+xs: List<&2,List<&2,Nat>>,+a: Nat,+x: Nat,+i: Nat,
         +ptr: Nat,+ls: W.Locals,+m: Nat) ->
  {attempt(0n,xs,a,x,i,ptr,ls,m) == branch(xs,x,i,S.Fault{}) : S.Value}:
  {==}

def step(+k: Nat,+xs: List<&2,List<&2,Nat>>,+a: Nat,+x: Nat,+i: Nat,
         +ptr: Nat,+ls: W.Locals,+m: Nat) ->
  {attempt(1n+k,xs,a,x,i,ptr,ls,m) == branch(xs,x,i,after(k,xs,a,x,i,ptr,ls,m)) : S.Value}:
  {==}

def load(+order: Cmp,v: Nat) -> S.Value:
  S.widen32(S.within(Cmp.is_lt(order),S.word(v)))

def loads(+order: Cmp,+v: Nat,+mark: Nat,+x: Nat,+tail: S.Value) ->
  {probes(order,Nat.is_eq(B.extend(31n,32n,v),x),S.word(B.extend(31n,32n,mark)),tail) ==
   S.choose(S.binary(S.Eq{},S.Exact{},load(order,v),S.word(x)),load(order,mark),tail) : S.Value}:
  match order:
    case LT{}: Q.reverse(Nat.is_eq(B.extend(31n,32n,v),x),S.word(B.extend(31n,32n,mark)),tail)
    case EQ{}: {==}
    case GT{}: {==}

def agree(+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+tail: S.Value,+m: Nat) ->
  {branch(xs,x,i,tail) == D.turn(S.table(xs),S.word(x),S.word(i),L.column(),S.Modulo{m},tail) : S.Value}:
  +order = Nat.cmp(i,S.rows(xs))
  +hit = Nat.is_eq(D.field(xs,i,0n),x)
  +body = probes(order,hit,S.word(D.field(xs,i,L.column())),tail)
  +c = Z.compare(i,0n)
  +row = S.row_at(xs,i)
  %loads(order,S.cell(row,0n),S.cell(row,L.column()),x,tail) :
    {branch(xs,x,i,tail) == S.choose(S.bit(Cmp.is_ge(c)),_,S.Good{D.miss()}) : S.Value}
  Equal.sym(S.Value,S.choose(S.bit(Cmp.is_ge(c)),body,S.Good{D.miss()}),branch(xs,x,i,tail),
    J.sign(c,body,S.Good{D.miss()}))

def walk(+k: Nat,+xs: List<&2,List<&2,Nat>>,+a: Nat,+x: Nat,+i: Nat,
         +ptr: Nat,+ls: W.Locals,+m: Nat) ->
  {attempt(k,xs,a,x,i,ptr,ls,m) == D.scan(1n+k,xs,x,i,L.column(),S.Modulo{m}) : S.Value}:
  match k:
    case 0n:
      %agree(xs,x,i,S.Fault{},m) : {attempt(0n,xs,a,x,i,ptr,ls,m) == _ : S.Value}
      stop(xs,a,x,i,ptr,ls,m)
    case 1n+ +j:
      +r = program(xs,a,ptr)
      next = advance(r,i,ready(r,x,i,ls))
      ih = walk(j,xs,a,x,DS.previous(i),ptr,next,m)
      +tail = after(j,xs,a,x,i,ptr,ls,m)
      %ih : {attempt(1n+j,xs,a,x,i,ptr,ls,m) ==
             D.turn(S.table(xs),S.word(x),S.word(i),L.column(),S.Modulo{m},_) : S.Value}
      %agree(xs,x,i,tail,m) :
        {attempt(1n+j,xs,a,x,i,ptr,ls,m) == _ : S.Value}
      step(j,xs,a,x,i,ptr,ls,m)
