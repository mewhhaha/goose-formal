import Base
import ./Capture.bend as C
import ./FrameOwner.bend as M
import ./FrameOwnerSource.bend as O
import ./FrameOwnerStart.bend as E
import ./FrameOwnerMachine.bend as X
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Target.bend as Target

# The compiled walk and its source agree with one rule, for all tables
# and register contents. The rule asks the byte-record query with the
# machine's arithmetic.
def Target.execution(xs,ys,id,f,r,d,h,e,g,m):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +m = m
  +i = S.bits64(id)
  +k = X.rule(m)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,id,f),S.Modulo{m}),M.run(k,xs,ys,i,f),O.source(k,xs,ys,i,f)) :
    {E.raw(E.site(r,d,h,e,g,ys),xs,ys,i,f,m,1n+S.rows(xs),E.budget(xs)) == _ : S.Value}
  E.execution(xs,ys,id,f,r,d,h,e,g,m)
