import Base
import ./FlatScanCalls.bend as C
import ./FlatScanOuter.bend as O
import ./FlatScanPath.bend as P
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Target.bend as T
import ./Wasm.bend as W

def owner(+a: R.ABI,+xs: K.Rows()) ->
  {R.owner(a,xs) == P.owner(a,xs) : W.Slot}:
  {==}

def recurse(+i: W.Immediate,+d: Nat,+n: Nat,c: W.Code) -> W.Code:
  W.descend_as(d,n,i,2n,W.layered(c,[i],T.queries(),d,n))

# The image query is not recursive. It calls other queries which can
# be recursive. The caller supplies the linked frame and helper pair.
def bodies(+xs: K.Rows(),+ys: K.Rows(),child: W.Code) -> C.Code:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  C.Bodies{W.layered(T.callee2798(),[],T.queries(),d,n),
    recurse(T.target2834(),d,n,T.callee2834()),recurse(T.target2815(),d,n,T.callee2815()),child}

def shape(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code) ->
  {O.ops(xs,ys,T.code(),T.target2816(),T.queries(),child) == C.ops(bodies(xs,ys,child)) : W.Code}:
  {==}
