import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T



import ./NumericState.bend as NS
import ./NumericForm.bend as NF
import ./NumericModel.bend as NM
import ./NumericChoice.bend as NC
import ./NumericMachine.bend as NA


import ./NumericBranches.bend as NX

def enter(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ty,r,p,h),m,xs) ==
    NA.open(False{},xs,S.bits64(ty),NS.Alone{r,p,h},T.inputs(xs,ty,r,p,h),m) : S.Value}:
  {==}

def execute(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ty,r,p,h),m,xs) == G.eval(C.tree(),C.inputs(xs,ty),S.Modulo{m}) : S.Value}:
  +params = T.inputs(xs,ty,r,p,h)
  +env = C.inputs(xs,ty)
  +mod : S.Policy = S.Modulo{m}
  +id = S.bits64(ty)
  %Equal.sym(S.Value,G.eval(C.tree(),env,mod),NF.run(xs,id,mod),NM.raw(xs,ty,mod)) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  %Equal.sym(S.Value,NF.run(xs,id,mod),NC.run(xs,id,mod),NC.normal(xs,id,mod)) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  %NX.open(False{},xs,id,NS.Alone{r,p,h},params,m) :
    {W.walk(T.code(),params,m,xs) == _ : S.Value}
  enter(xs,ty,r,p,h,m)

def T.execution(xs,ty,r,p,h,m):
  execute(xs,ty,r,p,h,m)
