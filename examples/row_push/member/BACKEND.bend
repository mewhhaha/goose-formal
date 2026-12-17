import Base
import ./OperandRows.bend as O
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W

def Target.execution(xs,base,field,record,data0,header0,m):
  +xs = xs
  +base = base
  +field = field
  +m = m
  +goal : S.Value = S.Good{O.member(xs,base,field)}
  +value = G.eval(C.tree(),C.inputs(xs,base,field),S.Modulo{m})
  Equal.trans(S.Value,W.run(Target.code(),Target.inputs(xs,base,field,record,data0,header0),m),goal,value,
    {==},Equal.sym(S.Value,value,goal,O.install(S.EmptyRecord{},xs,base,field,S.Modulo{m},{==},{==},{==})))
