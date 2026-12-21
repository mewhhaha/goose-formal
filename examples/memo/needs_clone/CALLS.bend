import Base
import ./Capture.bend as C
import ./CloneEntry.bend as E
import ./CloneRule.bend as R
import ./CloneSource.bend as P
import ./Contracts.bend as K
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Safety.calls(xs,ys,id,depth,allowed):
  +xs = xs
  +ys = ys
  +id = id
  +depth = depth
  +actual = G.eval(C.tree(),C.inputs(xs,ys,id,depth),S.Exact{})
  +required = G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id,depth),S.Exact{})
  +reply = R.result(S.Exact{},xs,ys,S.bits64(id),S.bits64(depth))
  Equal.trans(S.Value,required,reply,actual,P.checked(xs,ys,id,depth,E.checked(xs,ys,id,depth,allowed)),
    Equal.sym(S.Value,actual,reply,P.source(S.Exact{},xs,ys,id,depth)))
