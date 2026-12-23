import Base
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Goose.bend as G
import ./MarkTail.bend as K
import ./MarkTailSource.bend as P
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Safety.calls(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  +plain = G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})
  +result = K.value(xs,K.result(xs,ys,i))
  Equal.trans(S.Value,G.eval(Q.enforce(C.tree(),E.rules()),C.inputs(xs,ys,i),S.Exact{}),result,plain,
    P.source(True{},xs,ys,i,S.Exact{}),Equal.sym(S.Value,plain,result,P.source(False{},xs,ys,i,S.Exact{})))
