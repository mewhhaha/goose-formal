import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./RowRange.bend as D
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow
import ./NumericRange.bend as NR

# The optimized loop retains the alias row in local 8 across reads
# of the candidate count. The local holding first becomes the limit.
def program(xs: List<&2,List<&2,Nat>>,+ptrs: Mem.Pointers) -> W.Slot:
  cols : W.Slot = W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Word{},
                    W.Column{40n,5n,W.Word{},W.Column{80n,10n,W.Word{},W.Unknown{}}}}}
  data : W.Slot = W.Rows{Mem.first(ptrs),180n,cols,xs}
  W.Record{Mem.base(ptrs),0n,W.Cell{20n,W.Header{Mem.header(ptrs),data},W.Unknown{}}}

def limit(first: Nat) -> Nat:
  S.sum(64n,first,4n)

def ready(+r: W.Slot,+id: Nat,first: Nat,i: Nat,+ls: W.Locals) -> W.Locals:
  at = Mem.address(Mem.payload(r),id)
  W.SetAt{8n,at,W.SetAt{7n,W.Saved{},W.SetAt{6n,W.get(ls,6n),
        W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{i},W.SetAt{3n,W.Long{limit(first)},
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{id},W.SetAt{0n,r,ls}}}}}}}}}

def advance(+r: W.Slot,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{D.next(i)},W.SetAt{6n,Mem.payload(r),W.SetAt{9n,Mem.head(r),
        W.SetAt{5n,W.Long{i},ls}}}}

def finish(+total: Nat,f: W.Flow,+m: Nat) -> S.Value:
  miss = W.limited(Flow.miss(2n,W.Get{1n}),W.leave(f),m,total)
  exit : W.Code = W.Step{W.Get{7n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(exit,W.leave(miss),m,total))

def attempt(k: Nat,+xs: List<&2,List<&2,Nat>>,id: Nat,first: Nat,i: Nat,
            ptrs: Mem.Pointers,ls: W.Locals,+m: Nat) -> S.Value:
  r = program(xs,ptrs)
  finish(1n+S.rows(xs),I.run(k,Flow.ops(),ready(r,id,first,i,ls),m),m)

def after(k: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,
          +ptrs: Mem.Pointers,ls: W.Locals,m: Nat) -> S.Value:
  +r = program(xs,ptrs)
  attempt(k,xs,id,first,D.next(i),ptrs,advance(r,i,ready(r,id,first,i,ls)),m)

def probes(+order: Cmp,equal: Bool,i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Bool.not(equal)),tail,S.word(i)),S.Fault{}))

def branch(+xs: List<&2,List<&2,Nat>>,+id: Nat,first: Nat,+i: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,limit(first)))),S.word(id),
    probes(Nat.cmp(i,S.rows(xs)),Nat.is_eq(NR.field(xs,i),NR.field(xs,id)),i,tail))

def stop(+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,
         +ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {attempt(0n,xs,id,first,i,ptrs,ls,m) == branch(xs,id,first,i,S.Fault{}) : S.Value}:
  {==}

def step(+k: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,
         +ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {attempt(1n+k,xs,id,first,i,ptrs,ls,m) == branch(xs,id,first,i,after(k,xs,id,first,i,ptrs,ls,m)) : S.Value}:
  {==}
