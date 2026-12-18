import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./LAWS.bend as L
import ./SpanFlow.bend as Fl

# Unfold a last attempt with no more backedges, then one full
# iteration with an arbitrary continuation. Both use the quoted code.
def stop(+pair: L.Slices, +at: Nat, +i: Nat, +p: Nat, +q: Nat, +ls: W.Locals, +m: Nat) ->
  {Fl.attempt(0n,L.task(pair,at),i,p,q,ls,m) == Fl.branch(L.task(pair,at),i,S.Fault{}) : S.Value}:
  match pair:
    case L.Slices{a,b}: {==}

def step(+k: Nat,+pair: L.Slices, +at: Nat, +i: Nat, +p: Nat, +q: Nat, +ls: W.Locals, +m: Nat) ->
  {Fl.attempt(1n+k,L.task(pair,at),i,p,q,ls,m) ==
   Fl.branch(L.task(pair,at),i,Fl.after(k,L.task(pair,at),i,p,q,ls,m)) : S.Value}:
  match pair:
    case L.Slices{a,b}: {==}
