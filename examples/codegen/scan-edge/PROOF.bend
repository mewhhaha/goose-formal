import Base
import ./Event.bend as Event
import ./LAWS.bend as L
import ./ScanEdge.bend as E
import ./ScanPatch.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def checked(+edges: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+worker: Bool,+symbol: Nat,
            ok: {L.requires(worker,P.requires(xs,cap,at),symbol) == S.bit(True{}) : S.Value}) ->
  {E.source(worker,False{},edges,E.symbol(S.Exact{},symbol),xs,cap,at,b,L.tail(worker),7n,symbol,S.Exact{}) ==
    S.Good{E.result(worker,False{},edges,L.row(symbol),xs,cap,at,b,L.tail(worker),7n,symbol)} : S.Value}:
  match worker:
    case True{}: E.correct(False{},edges,xs,cap,at,b,L.tail(True{}),7n,symbol,ok)
    case False{}: E.narrowed(edges,symbol,P.state(xs,cap,at,b,L.tail(False{})),ok)

def L.scan_edge(edges,xs,cap,at,b,worker,symbol,ok):
  checked(edges,xs,cap,at,b,worker,S.bits64(symbol),ok)

def Safety.total(edges,xs,cap,at,b,worker,symbol,ok):
  (E.result(worker,False{},edges,L.row(S.bits64(symbol)),xs,cap,at,b,L.tail(worker),7n,S.bits64(symbol)),
    L.scan_edge(edges,xs,cap,at,b,worker,symbol,ok))

def Safety.satisfiable():
  ([],[[0n]],1n,0n,False{},True{},0n,{==})

# Only a worker calls the patch writer, so only that arm needs its rule.
def allowed(+worker: Bool,+pre: S.Value,+other: S.Value,+yes: S.Value,+no: S.Value,
            ok: {S.choose(S.bit(worker),pre,other) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(worker),S.choose(pre,yes,S.Fault{}),no) == S.choose(S.bit(worker),yes,no) : S.Value}:
  match worker:
    case True{}:
      %Equal.sym(S.Value,pre,S.bit(True{}),ok) : {S.choose(_,yes,S.Fault{}) == yes : S.Value}
      {==}
    case False{}: {==}

def Safety.calls(edges,xs,cap,at,b,worker,symbol,ok):
  +tail = L.tail(worker)
  +x = S.bits64(symbol)
  allowed(worker,P.requires(xs,cap,at),S.bit(Event.fits(x)),
    E.patched(False{},edges,xs,cap,at,b,tail,7n,x,S.Exact{}),
    E.pushed(False{},edges,E.symbol(S.Exact{},x),P.state(xs,cap,at,b,tail)),ok)
