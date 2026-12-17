import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./InitMachine.bend as A
import ./InitSource.bend as P
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(xs,i,key,p,a,h,m):
  +xs = xs
  +i = i
  +key = key
  +p = p
  +a = a
  +h = h
  +m = m
  +code = W.walk(Target.code(),Target.inputs(xs,i,key,p,a,h),m,xs)
  +out = L.result(xs,i,key)
  +entry = G.eval(C.tree(),C.inputs(xs,i,key),S.Modulo{m})
  Equal.trans(S.Value,code,out,entry,A.compiled(xs,i,key,p,a,h,m),
    Equal.sym(S.Value,entry,out,Equal.trans(S.Value,entry,Model.run(xs,i,key),out,
      P.source(xs,i,key,S.Modulo{m}),P.agreement(xs,i,key))))
