import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T


import ./RowMemory.bend as Mem

import ./NumericModel.bend as NM
import ./NumericChoice.bend as NC
import ./NumericMachine.bend as NA


import ./NumericBranches.bend as NX

def execute(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ty,r,p,h),m,xs) == G.eval(C.tree(),C.inputs(xs,ty),S.Modulo{m}) : S.Value}:
  +params = T.inputs(xs,ty,r,p,h)
  +env = C.inputs(xs,ty)
  +mod : S.Policy = S.Modulo{m}
  +id = S.bits64(ty)
  %Equal.sym(S.Value,G.eval(C.tree(),env,mod),NM.run(xs,id,mod),NM.raw(xs,ty,mod)) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  %Equal.sym(S.Value,NM.run(xs,id,mod),NC.run(xs,id,mod),NC.normal(xs,id,mod)) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  %NX.open(xs,id,Mem.At{r,p,h},params,m) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  NA.enter(xs,ty,r,p,h,m)

def T.execution(xs,ty,r,p,h,m):
  execute(xs,ty,r,p,h,m)
