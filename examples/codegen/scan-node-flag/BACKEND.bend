import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W
import ./ScanPatch.bend as P
import ./ScanFlags.bend as F
import ./LAWS.bend as L

def state(ys: List<&2,List<&2,Nat>>,cap: Nat,at: Nat,b: Bool,worker: Bool,value: Bool) -> S.Value:
  S.Good{P.state(ys,cap,at,b,F.role(worker,L.rest(value)))}

def branch(+zero: Bool,+worker: Bool,+value: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,
           +b: Bool,+node: Nat,+tag: Nat,+flag: Nat,+m: Nat) ->
  {S.choose(S.bit(Bool.not(zero)),F.machine(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(value)),
     F.machine(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(True{}))) ==
   F.source(S.choose(S.bit(zero),state(ys,cap,at,b,worker,True{}),state(ys,cap,at,b,worker,value)),
     4n,xs,1n,node,tag,flag,S.Modulo{m}) : S.Value}:
  match zero:
    case True{}: F.same(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(True{}),m)
    case False{}: F.same(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(value),m)

def words(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,+value: Bool,
          +node: Nat,+tag: Nat,+flag: Nat,r0: Nat,r1: Nat,d0: Nat,h0: Nat,d1: Nat,+m: Nat) ->
  {W.run_stores(Target.code(),Target.word_inputs(xs,ys,cap,at,b,worker,value,node,tag,flag,r0,r1,d0,h0,d1),m) ==
   F.source(S.choose(S.bit(Nat.is_eq(tag,0n)),state(ys,cap,at,b,worker,True{}),state(ys,cap,at,b,worker,value)),
     4n,xs,1n,node,tag,flag,S.Modulo{m}) : S.Value}:
  match worker:
    case True{}: branch(Nat.is_eq(tag,0n),True{},value,xs,ys,cap,at,b,node,tag,flag,m)
    case False{}: branch(Nat.is_eq(tag,0n),False{},value,xs,ys,cap,at,b,node,tag,flag,m)

def Target.execution(xs,ys,cap,at,b,worker,value,node,tag,flag,r0,r1,d0,h0,d1,m):
  words(xs,ys,cap,at,b,worker,value,S.bits64(node),S.bits64(tag),S.bits64(flag),r0,r1,d0,h0,d1,m)
