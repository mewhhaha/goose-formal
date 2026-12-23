import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./LenTarget.bend as Spec
import ./LenTargetSource.bend as Source
import ./LenTargetWorld.bend as O
import ./LenTargetResult.bend as Machine

def T.execution(text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image,m):
  +text = text
  +tokens = tokens
  +xs = xs
  +ys = ys
  +zs = zs
  +fs = fs
  +a = a
  +b = b
  +c = c
  +i = i
  +m = m
  +o : O.World = O.Make{text,tokens,xs,ys,zs,fs,a,b,c,i,p,q,r,dt,ht,dk,hk,d0,h0,d1,h1,d2,h2,d3,image}
  +tree = G.eval(C.tree(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Modulo{m})
  +out = Spec.result(text,tokens,xs,ys,zs,fs,b,c,i)
  Equal.trans(S.Value,W.walk_answer(T.code(),O.locals(o),m,xs),out,tree,Machine.compiled(o,m),
    Equal.sym(S.Value,tree,out,Source.source(text,tokens,xs,ys,zs,fs,a,b,c,i,S.Modulo{m})))
