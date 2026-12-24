import Base
import ./BINDINGS.bend as N
import ./GuardModel.bend as A
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as I
import ./RunDispatch.bend as D
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./SizePlan.bend as P

# The model of cc_self_run and cc_image_type for any caller.
def scan(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> D.Call():
  +v => N.guard_model(P.input(xs,ys),v)

def self(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.self_model(P.input(xs,ys),S.word(i)) == R.result(S.Exact{},xs,ys,i) : S.Value}:
  Equal.trans(S.Value,N.self_model(P.input(xs,ys),S.word(i)),D.run(xs,ys,i,scan(xs,ys)),R.result(S.Exact{},xs,ys,i),
    {==},D.agree(S.Exact{},xs,ys,i,scan(xs,ys),sign => live => kind => mode => A.raw(xs,ys,S.cell(S.row_at(ys,i),1n))))

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.image_model(P.input(xs,ys),S.word(i)) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  I.raw_model(xs,ys,i,N.image_model(P.input(xs,ys),S.word(i)),{==})
