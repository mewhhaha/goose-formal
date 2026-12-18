import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./Iteration.bend as I

import ./DownSweep.bend as DS
import ./DownMachine.bend as DM

import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow

def enter(+xs: List<&2,List<&2,Nat>>,+n: Nat,+key: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,n,key,r,p,h),m,xs) == DS.start(xs,n,S.bits64(key),S.Modulo{m}) : S.Value}:
  +params = T.inputs(xs,n,key,r,p,h)
  +ptrs : Mem.Pointers = Mem.At{r,p,h}
  +x = S.bits64(key)
  +i = DS.previous(n)
  +ls : W.Locals = W.SetAt{5n,W.Long{i},W.SetAt{3n,W.Saved{},params}}
  +k = S.rows(xs)
  +ready = DM.ready(DM.program(xs,n,ptrs),x,i,ls)
  +flow = I.run(k,Flow.ops(),ready,m)
  %DM.walk(k,xs,n,x,i,ptrs,ls,m) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  %I.ended_with(flow,m,1n+k) :
    {W.walk(T.code(),params,m,xs) == DM.finish(1n+k,_,m) : S.Value}
  {==}

def execute(+xs: List<&2,List<&2,Nat>>,+n: Nat,+key: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,n,key,r,p,h),m,xs) == G.eval(C.tree(),C.inputs(xs,n,key),S.Modulo{m}) : S.Value}:
  +env = C.inputs(xs,n,key)
  +mod : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,G.eval(C.tree(),env,mod),DS.start(xs,n,S.bits64(key),mod),User.raw(xs,n,key,mod)) :
    {W.walk(T.code(),T.inputs(xs,n,key,r,p,h),m,xs) == _ : S.Value}
  enter(xs,n,key,r,p,h,m)

def T.execution(xs,n,key,r,p,h,m):
  execute(xs,n,key,r,p,h,m)
