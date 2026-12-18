import Base
import ./Semantics.bend as S
import ./MarkSearch.bend as Q
import ./LastMark.bend as D
import ./LAWS.bend as L
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./Iteration.bend as I

import ./DownSweep.bend as DS
import ./MarkMachine.bend as DM

import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow

def enter(+xs: List<&2,List<&2,Nat>>,+key: Nat,+r: Nat,+p: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,key,r,p),m,xs) == D.start(xs,S.bits64(key),L.column(),S.Modulo{m}) : S.Value}:
  +params = T.inputs(xs,key,r,p)
  +prog = DM.program(xs,r,p)
  +x = S.bits64(key)
  +i = DS.previous(S.rows(xs))
  +ls : W.Locals = W.SetAt{3n,W.Long{i},W.SetAt{7n,Mem.head(prog),W.SetAt{6n,W.Saved{},params}}}
  +k = S.rows(xs)
  +ready = DM.ready(prog,x,i,ls)
  +flow = I.run(k,Flow.ops(),ready,m)
  %DM.walk(k,xs,r,x,i,p,ls,m) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  %I.ended_with(flow,m,1n+k) :
    {W.walk(T.code(),params,m,xs) == DM.finish(1n+k,_,m) : S.Value}
  {==}

def execute(+xs: List<&2,List<&2,Nat>>,+key: Nat,+r: Nat,+p: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,key,r,p),m,xs) == G.eval(C.tree(),C.inputs(xs,key),S.Modulo{m}) : S.Value}:
  +env = C.inputs(xs,key)
  +mod : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,G.eval(C.tree(),env,mod),D.start(xs,S.bits64(key),L.column(),mod),Q.raw(xs,key,mod)) :
    {W.walk(T.code(),T.inputs(xs,key,r,p),m,xs) == _ : S.Value}
  enter(xs,key,r,p,m)

def T.execution(xs,key,r,p,m):
  execute(xs,key,r,p,m)
