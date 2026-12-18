import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./PROOF.bend as User
import ./Wasm.bend as W
import ./LAWS.bend as L
import ./RowMatch.bend as F
import ./RowReverse.bend as Rev
import ./RowBranch.bend as J
import ./RowStack.bend as Stack
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow

def restore(pair: Bool, out: W.Code) -> W.Code:
  match pair:
    case True{}: Flow.restore(7n,6n,out)
    case False{}: Flow.restore(6n,5n,out)

def finish(+total: Nat, f: W.Flow, +m: Nat) -> S.Value:
  +pair = User.pair()
  +result = Bool.pick(Nat,pair,3n,2n)
  miss = Flow.miss(result,W.Boundary64{True{},0n})
  failed = Flow.execute(True{},miss,W.leave(f),m,total)
  exit = restore(pair,W.Step{W.Get{result},W.End{}})
  W.observe(Flow.execute(True{},exit,W.leave(failed),m,total))

def flow(n: Nat, i: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) -> W.Flow:
  ready = Stack.ready(User.pair(),Stack.program(xs,ptrs),x,y,i,ls)
  Flow.flow(True{},40n,n,ready,copied,m)

def attempt(n: Nat, i: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) -> S.Value:
  finish(1n+S.rows(xs),flow(n,i,xs,x,y,ptrs,ls,copied,m),m)

def after(k: Nat, +i: Nat, +j: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) -> S.Value:
  +r = Stack.program(xs,ptrs)
  ready = Stack.ready(User.pair(),r,x,y,i,ls)
  attempt(k,j,xs,x,y,ptrs,Stack.advance(User.pair(),r,j,ready),Mem.data(Mem.payload(r),j),m)

def check(+i: Nat, sign: Bool, +j: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query, tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_le(Z.order(sign,False{},i,0n))),S.Good{F.fallback(q)},
    J.bounds(J.Embedded{},Nat.cmp(j,S.rows(xs)),q,S.row_at(xs,j),tail))

def turn(+k: Nat, +i: Nat, sign: Bool, +j: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) -> S.Value:
  check(i,sign,j,xs,L.find(x,y),after(k,i,j,xs,x,y,ptrs,ls,copied,m))

# Prove the fuel boundary before substituting the initial zero of
# an empty table. An erroneous decrement at zero then fails on the
# guard, without first reducing the entire wrapped word.
def exhausted(+i: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) ->
  {attempt(0n,i,xs,x,y,ptrs,ls,copied,m) ==
   check(i,Z.high(63n,i),S.difference(64n,i,1n),xs,L.find(x,y),S.Fault{}) : S.Value}:
  {==}

def stop(+xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) ->
  {attempt(0n,0n,xs,x,y,ptrs,ls,copied,m) == S.Good{Rev.answer(0n,xs,L.find(x,y))} : S.Value}:
  exhausted(0n,xs,x,y,ptrs,ls,copied,m)

def step(+k: Nat, +i: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat,
            +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) ->
  {attempt(1n+k,i,xs,x,y,ptrs,ls,copied,m) ==
   turn(k,i,Z.high(63n,i),S.difference(64n,i,1n),xs,x,y,ptrs,ls,copied,m) : S.Value}:
  {==}
