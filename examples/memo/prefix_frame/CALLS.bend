import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./PrefixEntry.bend as E
import ./PrefixRule.bend as R
import ./PrefixSource.bend as P
import ./Requires.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Safety.calls(xs,ys,id,allowed):
  +xs = xs
  +ys = ys
  +id = id
  +actual = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +required = G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{})
  +reply = R.result(S.Exact{},xs,ys,S.bits64(id))
  Equal.trans(S.Value,required,reply,actual,P.checked(xs,ys,id,E.checked(xs,ys,id,allowed)),
    Equal.sym(S.Value,actual,reply,P.source(S.Exact{},xs,ys,id)))
