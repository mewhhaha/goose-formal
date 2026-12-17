import Base
import ./LAWS.bend as L
import ./ScanPatch.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def checked(+worker: Bool,+on: Bool,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+node: Nat,
            ok: {L.require(worker,on,P.requires(xs,cap,at)) == S.bit(True{}) : S.Value}) ->
  {S.choose(L.gate(worker,on),P.source(xs,cap,at,b,L.tail(worker),10n,node,S.Exact{}),
     S.Good{P.state(xs,cap,at,b,L.tail(worker))}) ==
    S.Good{L.result(worker,on,xs,cap,at,b,node)} : S.Value}:
  match worker on:
    case True{} True{}: P.correct(xs,cap,at,b,L.tail(True{}),10n,node,ok)
    case True{} False{}: {==}
    case False{} _: {==}

def L.print_root(xs,cap,at,b,worker,node,ok):
  checked(worker,L.nonnegative(S.bits64(node)),xs,cap,at,b,S.bits64(node),ok)

def Safety.total(xs,cap,at,b,worker,node,ok):
  (L.result(worker,L.nonnegative(S.bits64(node)),xs,cap,at,b,S.bits64(node)),
    L.print_root(xs,cap,at,b,worker,node,ok))

def Safety.satisfiable():
  ([[0n]],1n,0n,False{},True{},0n,{==})

def allowed(+worker: Bool,+on: Bool,+pre: S.Value,+yes: S.Value,+no: S.Value,
            ok: {L.require(worker,on,pre) == S.bit(True{}) : S.Value}) ->
  {S.choose(L.gate(worker,on),S.choose(pre,yes,S.Fault{}),no) == S.choose(L.gate(worker,on),yes,no) : S.Value}:
  match worker on:
    case True{} True{}:
      %Equal.sym(S.Value,pre,S.bit(True{}),ok) : {S.choose(_,yes,S.Fault{}) == yes : S.Value}
      {==}
    case True{} False{}: {==}
    case False{} _: {==}

def Safety.calls(xs,cap,at,b,worker,node,ok):
  allowed(worker,L.nonnegative(S.bits64(node)),P.requires(xs,cap,at),
    P.source(xs,cap,at,b,L.tail(worker),10n,S.bits64(node),S.Exact{}),
    S.Good{P.state(xs,cap,at,b,L.tail(worker))},ok)
