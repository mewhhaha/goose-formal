import Base
import ./LinearDecision.bend as D
import ./PathUse.bend as U
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./LinearSafety.bend as Safe
import ./Capture.bend as C
import ./Goose.bend as G
import ./LinearSource.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,zs,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,zs,i),S.Exact{})) : Maybe<&2,Bool>}:
  %P.translation(xs,ys,zs,i) : {Model.run(xs,ys,zs,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,ys,zs,i,ok):
  Safe.total(xs,ys,zs,i,ok)

def Safety.satisfiable():
  ([[0n,0n,17n]],[[0n]],[[0n]],0n,{==})

def Safety.calls(xs,ys,zs,i,ok):
  +xs = xs
  +ys = ys
  +zs = zs
  +i = i
  Safe.calls(xs,ys,zs,i,Safe.conditions(xs,ys,zs,i,ok))

def L.decision(xs,ys,zs,i):
  +xs = xs
  +ys = ys
  +zs = zs
  +i = i
  %P.decision(xs,ys,zs,i) : {Model.run(xs,ys,zs,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.cycle(xs,ys,zs,i,active,take,back):
  +xs = xs
  +ys = ys
  +zs = zs
  +i = i
  %U.stuck(1n+S.rows(xs),xs,7n,True{},D.gate(),i,active,take,back) :
    {Model.run(xs,ys,zs,i) == S.predicate(D.finish(L.storage(),xs,ys,zs,_)) : Maybe<&2,Bool>}
  L.decision(xs,ys,zs,i)
