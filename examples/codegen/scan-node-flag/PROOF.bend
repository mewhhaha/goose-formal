import Base
import ./LAWS.bend as L
import ./ScanFlags.bend as F
import ./ScanPatch.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def state(ys: List<&2,List<&2,Nat>>,cap: Nat,at: Nat,b: Bool,worker: Bool,value: Bool) -> S.Value:
  S.Good{P.state(ys,cap,at,b,F.role(worker,L.rest(value)))}

def checked(+zero: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
            +value: Bool,+node: Nat,+tag: Nat,+flag: Nat,
            ok: {F.requires(worker,xs,node,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {F.source(S.choose(S.bit(zero),state(ys,cap,at,b,worker,True{}),state(ys,cap,at,b,worker,value)),
     4n,xs,1n,node,tag,flag,S.Exact{}) ==
    S.Good{F.update(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(Bool.pick(Bool,zero,True{},value)))} : S.Value}:
  match zero:
    case True{}: F.correct(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(True{}),ok)
    case False{}: F.correct(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(value),ok)

def L.node_flag(xs,ys,cap,at,b,worker,value,node,tag,flag,ok):
  checked(Nat.is_eq(S.bits64(tag),0n),xs,ys,cap,at,b,worker,value,S.bits64(node),S.bits64(tag),S.bits64(flag),ok)

def Safety.total(xs,ys,cap,at,b,worker,value,node,tag,flag,ok):
  (L.result(xs,ys,cap,at,b,worker,value,S.bits64(node),S.bits64(tag),S.bits64(flag)),
    L.node_flag(xs,ys,cap,at,b,worker,value,node,tag,flag,ok))

def Safety.satisfiable():
  ([[0n,0n]],[[0n]],1n,0n,False{},True{},False{},0n,0n,2n,{==})

def tested(+zero: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,
           +value: Bool,+node: Nat,+tag: Nat,+flag: Nat,
           ok: {F.requires(worker,xs,node,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {S.bind(S.choose(S.bit(zero),state(ys,cap,at,b,worker,True{}),state(ys,cap,at,b,worker,value)),+ps =>
     F.tested(ps,4n,xs,1n,node,tag,flag)) ==
   F.source(S.choose(S.bit(zero),state(ys,cap,at,b,worker,True{}),state(ys,cap,at,b,worker,value)),
     4n,xs,1n,node,tag,flag,S.Exact{}) : S.Value}:
  match zero:
    case True{}: F.calls(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(True{}),ok)
    case False{}: F.calls(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,L.rest(value),ok)

def Safety.calls(xs,ys,cap,at,b,worker,value,node,tag,flag,ok):
  tested(Nat.is_eq(S.bits64(tag),0n),xs,ys,cap,at,b,worker,value,S.bits64(node),S.bits64(tag),S.bits64(flag),ok)
