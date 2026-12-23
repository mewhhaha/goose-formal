import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./NumericRange.bend as NR
import ./NumericForm.bend as NF
import ./NumericWalk.bend as NW

def env(+xs: List<&2,List<&2,Nat>>,+ty: Nat,p: S.Policy) -> G.Env:
  +v = NF.row(xs,S.bits64(ty))
  G.Bind{3n,NF.first(v,p),G.Bind{3n,S.word(2n),G.Bind{2n,v,C.inputs(xs,ty)}}}

def raw(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ty),p) == NF.run(xs,S.bits64(ty),p) : S.Value}:
  +id = S.bits64(ty)
  +v = NF.row(xs,id)
  %NW.walk(1n+S.rows(xs),True{},env(xs,ty,p),NF.first(v,p),p) :
    {G.eval(C.tree(),C.inputs(xs,ty),p) == NF.body(id,v,p,_) : S.Value}
  {==}

def model(+xs: List<&2,List<&2,Nat>>,+ty: Nat) ->
  {M.run(xs,ty) == NF.run(xs,S.bits64(ty),S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +id = S.bits64(ty)
  +v = NF.row(xs,id)
  %NW.walk(1n+S.rows(xs),False{},env(xs,ty,p),NF.first(v,p),p) :
    {M.run(xs,ty) == NF.body(id,v,p,_) : S.Value}
  {==}
