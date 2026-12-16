import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./PROOF.bend as P
import ./LAWS.bend as L
import ./Goose.bend as G
import ./Capture.bend as C

def Target.execution(xs,base,frame,coro,field,record,data0,header0,m):
  +xs = xs
  +frame = frame
  +coro = coro
  +field = field
  +m = m
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,base,frame,coro,field),S.Modulo{m}),
    S.Good{L.answer(xs,frame,coro,field)},
    P.compute(xs,frame,coro,field,S.Modulo{m},{==},{==},{==},{==},{==}))
