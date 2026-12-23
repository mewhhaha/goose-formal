import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./PROOF.bend as P
import ./Requires.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./StageCalls.bend as A
import ./StageCapture.bend as F
import ./StageRule.bend as Rule

def Safety.calls(xs,ys,id,allowed):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +p : S.Policy = S.Exact{}
  +env = C.inputs(xs,ys,id)
  +tree = K.enforce(C.tree(),Q.rules())
  +reply = Rule.result(p,xs,ys,i)
  Equal.trans(S.Value,G.eval(tree,env,p),reply,G.eval(C.tree(),env,p),
    P.observe(tree,A.program(),env,F.input(xs,ys,i),p,reply,{==},{==},A.result(xs,ys,i,allowed)),
    Equal.sym(S.Value,G.eval(C.tree(),env,p),reply,P.source(p,xs,ys,id)))
