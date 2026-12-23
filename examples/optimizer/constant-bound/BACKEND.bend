import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./ConstantBound.bend as A
import ./ConstantBoundMachine.bend as Machine
import ./ConstantBoundSource.bend as P

def T.execution(xs,limit,key,r,p,h,m):
  +xs = xs
  +limit = limit
  +key = key
  +r = r
  +p = p
  +h = h
  +m = m
  +code = W.walk(T.code(),T.inputs(xs,limit,key,r,p,h),m,xs)
  +goal = G.eval(C.tree(),C.inputs(xs,limit,key),S.Modulo{m})
  +out = A.result(S.Modulo{m},xs,limit,S.bits64(key))
  Equal.trans(S.Value,code,out,goal,Machine.compiled(xs,limit,key,r,p,h,m),
    Equal.sym(S.Value,goal,out,P.source(xs,limit,key,S.Modulo{m})))
