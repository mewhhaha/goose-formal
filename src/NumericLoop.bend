import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Sequence.bend as Q
import ./RowRange.bend as D
import ./RowBranch.bend as J
import ./RowMemory.bend as Mem
import ./NumericRange.bend as NR
import ./NumericState.bend as NS

def loads(+order: Cmp,+v: Nat,+x: Nat,+i: Nat,+tail: S.Value) ->
  {NS.probes(order,Nat.is_eq(v,x),i,tail) ==
   S.choose(S.binary(S.Eq{},S.Exact{},S.within(Cmp.is_lt(order),S.word(v)),S.word(x)),S.word(i),tail) : S.Value}:
  match order:
    case LT{}: Q.reverse(Nat.is_eq(v,x),S.word(i),tail)
    case EQ{}: {==}
    case GT{}: {==}

def agree(+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,+tail: S.Value,+m: Nat) ->
  {NS.branch(xs,id,first,i,tail) ==
   NR.turn(S.table(xs),S.word(id),S.word(NR.field(xs,id)),S.word(first),S.word(i),S.Modulo{m},tail) : S.Value}:
  +order = Nat.cmp(i,S.rows(xs))
  +hit = Nat.is_eq(NR.field(xs,i),NR.field(xs,id))
  +c = Z.compare(i,NS.limit(first))
  %loads(order,NR.field(xs,i),NR.field(xs,id),i,tail) :
    {NS.branch(xs,id,first,i,tail) == S.choose(S.bit(Cmp.is_lt(c)),_,S.word(id)) : S.Value}
  J.sign(c,S.word(id),NS.probes(order,hit,i,tail))

def walk(+call: Bool,+k: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,+i: Nat,
         +ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) ->
  {NS.attempt(call,k,xs,id,first,i,ptrs,ls,m) ==
   NR.scan(1n+k,xs,id,NR.field(xs,id),first,i,S.Modulo{m}) : S.Value}:
  match k:
    case 0n:
      %agree(xs,id,first,i,S.Fault{},m) : {NS.attempt(call,0n,xs,id,first,i,ptrs,ls,m) == _ : S.Value}
      NS.stop(call,xs,id,first,i,ptrs,ls,m)
    case 1n+ +j:
      +r = NS.program(xs,ptrs)
      next = NS.advance(r,i,NS.ready(r,id,first,i,ls))
      ih = walk(call,j,xs,id,first,D.next(i),ptrs,next,m)
      +tail = NS.after(call,j,xs,id,first,i,ptrs,ls,m)
      %ih : {NS.attempt(call,1n+j,xs,id,first,i,ptrs,ls,m) ==
             NR.turn(S.table(xs),S.word(id),S.word(NR.field(xs,id)),S.word(first),S.word(i),S.Modulo{m},_) : S.Value}
      %agree(xs,id,first,i,tail,m) :
        {NS.attempt(call,1n+j,xs,id,first,i,ptrs,ls,m) == _ : S.Value}
      NS.step(call,j,xs,id,first,i,ptrs,ls,m)
