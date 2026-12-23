import Base
import ./ScanRegion.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+worker: Bool,+node: Nat,
        +value: Nat,r0: Nat,r1: Nat,d0: Nat,h0: Nat,d1: Nat,m: Nat) ->
  {W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,len,over,worker,node,value,r0,r1,d0,h0,d1),m) ==
    R.machine(worker,xs,ys,cap,len,over,node,value) : S.Value}:
  match worker:
    case True{}: {==}
    case False{}: {==}

def words(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+len: Nat,+over: Bool,+worker: Bool,+node: Nat,
          +value: Nat,+r0: Nat,+r1: Nat,+d0: Nat,+h0: Nat,+d1: Nat,+m: Nat) ->
  {W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,len,over,worker,node,value,r0,r1,d0,h0,d1),m) ==
    R.source(worker,xs,ys,cap,len,over,node,value,S.Modulo{m}) : S.Value}:
  Equal.trans(S.Value,W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,len,over,worker,node,value,r0,r1,d0,h0,d1),m),
    R.machine(worker,xs,ys,cap,len,over,node,value),R.source(worker,xs,ys,cap,len,over,node,value,S.Modulo{m}),
    run(xs,ys,cap,len,over,worker,node,value,r0,r1,d0,h0,d1,m),R.same(worker,xs,ys,cap,len,over,node,value,m))

def Target.execution(xs,ys,cap,len,over,worker,node,value,r0,r1,d0,h0,d1,m):
  match worker:
    case True{}: words(xs,ys,cap,len,over,True{},S.bits64(node),value,r0,r1,d0,h0,d1,m)
    case False{}: words(xs,ys,cap,len,over,False{},S.bits64(node),value,r0,r1,d0,h0,d1,m)
