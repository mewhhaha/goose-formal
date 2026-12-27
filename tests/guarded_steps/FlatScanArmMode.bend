import Base
import ./FlatScanRegion.bend as R
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailRule.bend as K

# The captured program accepts any arithmetic policy. The generated
# model is exact. It can be compared with the checked or plain rule.
type Run is Data:
  Source{mode: K.Mode}
  Model{}
  PlainModel{}

def mode(q: Run) -> K.Mode:
  match q:
    case Source{m}: m
    case Model{}: K.Checked{}
    case PlainModel{}: K.Plain{S.Exact{}}

def source(q: Run) -> Bool:
  match q:
    case Source{m}: True{}
    case Model{}: False{}
    case PlainModel{}: False{}

def policy(q: Run) -> S.Policy:
  K.policy(mode(q))

# Projection needs no numeric comparisons. The full block equality
# below verifies the slots and control flow around the returned arm.
def reference(x: G.Expr) -> G.Expr:
  match x:
    case G.Block{e}: reference(e)
    case G.Let{_,G.Share{G.Second{G.Block{G.If{_,G.Let{_,G.Share{e},_},_}}}},_}: R.arm(e)
    case G.Let{_,_,tail}: reference(tail)
    case _: G.Abort{}

def code(xs: K.Rows(),ys: K.Rows(),id: Nat) -> G.Expr:
  reference(R.selected(xs,ys,id))

def prepared(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {R.selected(xs,ys,id) == R.block(1n+S.rows(xs),code(xs,ys,id)) : G.Expr}:
  {==}
