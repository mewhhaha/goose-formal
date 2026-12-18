import Base
import ./Semantics.bend as S
import ./RowState.bend as St
import ./PROOF.bend as User
import ./Wasm.bend as W
import ./LAWS.bend as L
import ./RowRange.bend as D
import ./RowBranch.bend as J
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow

def saved(style: J.Style) -> Bool:
  match style:
    case J.Copied{}: True{}
    case J.Classified{}: True{}
    case _: False{}

def result(style: J.Style) -> Nat:
  match style:
    case J.Mapped{}: 3n
    case _: 2n

def fallback(style: J.Style) -> W.Instr:
  match style:
    case J.Copied{}: W.Boundary64{True{},0n}
    case J.Mapped{}: W.Get{1n}
    case _: W.False32{}

def leave(style: J.Style, code: W.Code) -> W.Code:
  match style:
    case J.Copied{}: Flow.restore(7n,6n,code)
    case J.Classified{}: Flow.restore(4n,3n,code)
    case J.Mapped{}: W.Step{W.Get{8n},W.Step{W.WriteSP{},code}}
    case _: W.Step{W.Get{3n},W.Step{W.WriteSP{},code}}

def finish(+total: Nat, f: W.Flow, +m: Nat) -> S.Value:
  +style = User.style()
  failed = Flow.execute(saved(style),Flow.miss(result(style),fallback(style)),W.leave(f),m,total)
  exit = leave(style,W.Step{W.Get{result(style)},W.End{}})
  W.observe(Flow.execute(saved(style),exit,W.leave(failed),m,total))

def attempt(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) -> S.Value:
  +len = L.end(xs,limit)
  +r = St.program(xs,len,ptrs)
  ready = St.ready(User.style(),r,x,len,i,ls)
  finish(1n+S.rows(xs),Flow.flow(saved(User.style()),24n,n,ready,copied,m),m)

def after(k: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) -> S.Value:
  +len = L.end(xs,limit)
  +r = St.program(xs,len,ptrs)
  ready = St.ready(User.style(),r,x,len,i,ls)
  attempt(k,xs,limit,x,D.next(i),ptrs,
    St.advance(User.style(),r,len,i,ready),Mem.data(Mem.payload(r),i),m)

def stop(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) ->
  {attempt(0n,xs,limit,x,i,ptrs,ls,copied,m) ==
   J.one(User.style(),L.signed(),i,L.end(xs,limit),xs,L.find(x),S.Fault{}) : S.Value}:
  {==}

def step(+k: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) ->
  {attempt(1n+k,xs,limit,x,i,ptrs,ls,copied,m) ==
   J.one(User.style(),L.signed(),i,L.end(xs,limit),xs,L.find(x),after(k,xs,limit,x,i,ptrs,ls,copied,m)) : S.Value}:
  {==}

# Remaining backedges. The guard can still exit when none are left.
def walk(+n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat,
    +ptrs: Mem.Pointers, +ls: W.Locals, +copied: W.Slot, +m: Nat) ->
  {attempt(n,xs,limit,x,i,ptrs,ls,copied,m) ==
   D.run(1n+n,S.Modulo{m},L.signed(),i,L.end(xs,limit),xs,L.find(x)) : S.Value}:
  match n:
    case 0n:
      %J.agrees(User.style(),L.signed(),i,L.end(xs,limit),xs,L.find(x),S.Fault{}) :
        {attempt(0n,xs,limit,x,i,ptrs,ls,copied,m) == _ : S.Value}
      stop(xs,limit,x,i,ptrs,ls,copied,m)
    case 1n+j:
      +k = j
      +len = L.end(xs,limit)
      +r = St.program(xs,len,ptrs)
      ready = St.ready(User.style(),r,x,len,i,ls)
      ih = walk(k,xs,limit,x,D.next(i),ptrs,
        St.advance(User.style(),r,len,i,ready),Mem.data(Mem.payload(r),i),m)
      +more = after(k,xs,limit,x,i,ptrs,ls,copied,m)
      %ih : {attempt(1n+k,xs,limit,x,i,ptrs,ls,copied,m) ==
        D.enter(L.signed(),i,L.end(xs,limit),xs,L.find(x),_) : S.Value}
      %J.agrees(User.style(),L.signed(),i,L.end(xs,limit),xs,L.find(x),more) :
        {attempt(1n+k,xs,limit,x,i,ptrs,ls,copied,m) == _ : S.Value}
      step(k,xs,limit,x,i,ptrs,ls,copied,m)
