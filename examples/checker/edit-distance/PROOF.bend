import Base
import ./Semantics.bend as Semantics
import ./Model.bend as Model
import ./Capture.bend as Capture
import ./Goose.bend as Goose
import ./BINDINGS.bend as Bindings
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def translation(+xs:List<&2,Nat>,+ys:List<&2,Nat>,+limit:Nat) ->
  {Model.run(xs,ys,limit) == Goose.eval(Capture.tree(),Capture.inputs(xs,ys,limit),Semantics.Exact{}) : Semantics.Value}:
  Bindings.sourcequery_translation(xs,ys,limit)

def Laws.answer(xs,ys,limit,allowed):
  Bindings.distanceexact_total(xs,ys,limit,allowed)

def Safety.total(xs,ys,limit,allowed):
  (Semantics.Word{Bindings.distancespec_answer(xs,ys,limit)},Laws.answer(xs,ys,limit,allowed))

def Safety.satisfiable():
  ([],([], (0n,Bindings.entry_witness())))
