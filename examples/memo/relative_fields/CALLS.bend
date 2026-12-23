import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./RelativeEntry.bend as E
import ./RelativeRule.bend as Q
import ./RelativeSource.bend as R
import ./Requires.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Safety.calls(xs,ys,id,own,allowed):
  +xs = xs
  +ys = ys
  +id = id
  +own = own
  +p : S.Policy = S.Exact{}
  +env = C.inputs(xs,ys,id,own)
  +tree = K.enforce(C.tree(),N.rules())
  +reply = Q.result(own,p,xs,ys,id)
  Equal.trans(S.Value,G.eval(tree,env,p),reply,G.eval(C.tree(),env,p),
    R.checked(own,xs,ys,id,E.checked(xs,ys,id,own,allowed)),
    Equal.sym(S.Value,G.eval(C.tree(),env,p),reply,R.source(own,p,xs,ys,id)))
