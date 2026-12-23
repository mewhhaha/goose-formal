import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./NumericForm.bend as NF
import ./NumericModel.bend as NM
import ./NumericResult.bend as NU

def translation(+xs: List<&2,List<&2,Nat>>,+ty: Nat) ->
  {M.run(xs,ty) == G.eval(C.tree(),C.inputs(xs,ty),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ty),S.Exact{}),
    NF.run(xs,S.bits64(ty),S.Exact{}),NM.raw(xs,ty,S.Exact{})) : {M.run(xs,ty) == _ : S.Value}
  NM.model(xs,ty)

def L.numeric(xs,ty,ok):
  +xs = xs
  +ty = ty
  +id = S.bits64(ty)
  %Equal.sym(S.Value,M.run(xs,ty),NF.run(xs,id,S.Exact{}),NM.model(xs,ty)) :
    {_ == S.word(L.result(xs,id)) : S.Value}
  NU.total(xs,id,ok)

def Safety.total(xs,ty,ok):
  +xs = xs
  +ty = ty
  (S.Word{L.result(xs,S.bits64(ty))},L.numeric(xs,ty,ok))

def Safety.satisfiable():
  ([],0n,{==})
