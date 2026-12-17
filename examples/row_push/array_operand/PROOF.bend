import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./OperandDecision.bend as D
import ./OperandSafety.bend as Safe
import ./OperandSource.bend as P
import ./PathUse.bend as U
import ./Safety.bend as Safety
import ./Semantics.bend as S

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +t: Nat, +b: Nat) ->
  {Model.run(xs,ys,a,t,b) == G.eval(C.tree(),C.inputs(xs,ys,a,t,b),S.Exact{}) : S.Value}:
  P.translation(xs,ys,a,t,b)

def L.constructs(xs,ys,a,t,b,ok):
  +xs = xs
  +ys = ys
  +a = a
  +t = t
  +b = b
  Safe.constructs(xs,ys,a,t,b,Safe.conditions(xs,ys,a,t,b,ok))

def Safety.total(xs,ys,a,t,b,ok):
  +xs = xs
  +ys = ys
  +a = a
  +t = t
  +b = b
  Safe.total(xs,ys,a,t,b,Safe.conditions(xs,ys,a,t,b,ok))

def Safety.calls(xs,ys,a,t,b,ok):
  +xs = xs
  +ys = ys
  +a = a
  +t = t
  +b = b
  Safe.calls(xs,ys,a,t,b,Safe.conditions(xs,ys,a,t,b,ok))

def Safety.satisfiable():
  ([[0n]],[[8n]],3n,0n,0n,{==})

def L.cycle(xs,ys,a,t,b,active,reference,back):
  +xs = xs
  +ys = ys
  +a = a
  +t = t
  +b = b
  %U.stuck(1n+S.rows(ys),ys,1n,False{},D.gate(),t,active,reference,back) :
    {Model.run(xs,ys,a,t,b) == P.after(C.tree(),xs,ys,a,t,b,_,S.Exact{}) : S.Value}
  Equal.trans(S.Value,Model.run(xs,ys,a,t,b),Safe.execute(xs,ys,a,t,b),
    P.after(C.tree(),xs,ys,a,t,b,D.endpoint(ys,t),S.Exact{}),
    P.translation(xs,ys,a,t,b),P.path(xs,ys,a,t,b,S.Exact{}))
