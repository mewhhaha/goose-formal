import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageGraph.bend as H
import ./RegionGraph.bend as J
import ./RegionRule.bend as R
import ./RegionSource.bend as P
import ./Requires.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./Token.bend as V

# Use the graph conjunct at entry. Each selected edge supplies the
# recursive graph certificate on its current receiver.
def ranked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: {J.allowed(xs,ys,i) == True{} : Bool}) ->
  J.Safe(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),1n,xs,ys,D.At{i}):
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  U.left(J.valid(s,1n,xs,ys,D.At{i}),S.region_budget(H.shape(),13n,4n,J.memo(),xs,ys,i),ok)

def Safety.calls(xs,ys,id,allowed):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +b = J.allowed(xs,ys,i)
  ok = V.enabled(True{},b,V.yes(S.bit(b),allowed))
  +actual = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +required = G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{})
  +reply = R.result(S.Exact{},xs,ys,i)
  Equal.trans(S.Value,required,reply,actual,P.checked(xs,ys,id,ranked(xs,ys,i,ok)),
    Equal.sym(S.Value,actual,reply,P.source(S.Exact{},xs,ys,id)))
