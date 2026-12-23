import Base
import ./LAWS.bend as L
import ./ScanEdge.bend as E
import ./ScanPatch.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def checked(+edges: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,+node: Nat,+target: Nat,
            ok: {L.requires(worker,P.requires(xs,cap,at)) == S.bit(True{}) : S.Value}) ->
  {E.source(worker,True{},edges,L.item(node,target),xs,cap,at,b,L.tail(worker,node),12n,target,S.Exact{}) ==
    S.Good{E.result(worker,True{},edges,L.row(node,target),xs,cap,at,b,L.tail(worker,node),12n,target)} : S.Value}:
  match worker:
    case True{}: E.correct(True{},edges,xs,cap,at,b,L.tail(True{},node),12n,target,ok)
    case False{}: {==}

def L.scan_capture_edge(edges,xs,cap,at,b,worker,node,target,ok):
  checked(edges,xs,cap,at,b,worker,node,S.bits64(target),ok)

def Safety.total(edges,xs,cap,at,b,worker,node,target,ok):
  (E.result(worker,True{},edges,L.row(node,S.bits64(target)),xs,cap,at,b,L.tail(worker,node),12n,S.bits64(target)),
    L.scan_capture_edge(edges,xs,cap,at,b,worker,node,target,ok))

def Safety.satisfiable():
  ([],[[0n]],1n,0n,False{},True{},0n,0n,{==})

# Only a worker calls the patch writer, so only that arm needs its rule.
def allowed(+worker: Bool,+pre: S.Value,+other: S.Value,+yes: S.Value,+no: S.Value,
            ok: {S.choose(S.bit(worker),pre,other) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(worker),S.choose(pre,yes,S.Fault{}),no) == S.choose(S.bit(worker),yes,no) : S.Value}:
  match worker:
    case True{}:
      %Equal.sym(S.Value,pre,S.bit(True{}),ok) : {S.choose(_,yes,S.Fault{}) == yes : S.Value}
      {==}
    case False{}: {==}

def Safety.calls(edges,xs,cap,at,b,worker,node,target,ok):
  +tail = L.tail(worker,node)
  +x = S.bits64(target)
  allowed(worker,P.requires(xs,cap,at),S.bit(True{}),
    E.patched(True{},edges,xs,cap,at,b,tail,12n,x,S.Exact{}),
    E.pushed(True{},edges,L.item(node,x),P.state(xs,cap,at,b,tail)),ok)
