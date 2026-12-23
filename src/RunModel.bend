import Base
import ./BINDINGS.bend as N
import ./GuardModel.bend as A
import ./Model.bend as M
import ./RunDispatch.bend as D
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./SizePlan.bend as P

def child(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> D.Call():
  +v => N.guard_model(P.input(xs,ys),v)

def projection(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == D.run(xs,ys,S.bits64(id),child(xs,ys)) : S.Value}:
  {==}

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  Equal.trans(S.Value,M.run(xs,ys,id),D.run(xs,ys,i,child(xs,ys)),R.result(S.Exact{},xs,ys,i),
    projection(xs,ys,id),D.agree(S.Exact{},xs,ys,i,child(xs,ys),sign => live => kind => mode =>
      A.raw(xs,ys,S.cell(S.row_at(ys,i),1n))))
