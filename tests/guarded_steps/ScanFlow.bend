import Base
import ./Wasm.bend as W

# W.bounded dispatches the signed i32 cursor profile to W.rounds.
# Its repeated pass uses W.iteration, including for every nested call.
def run(code: W.Code,flow: W.Flow,m: Nat) -> W.Flow:
  W.machine(~W.nested,code,flow,m,0n,0n,0n)

def end(+f: W.Flow,+m: Nat) -> {run(W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Fork{b,l,r}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code,+b: Bool,+l: W.Flow,+r: W.Flow,+m: Nat) ->
  {run(code,W.Fork{b,l,r},m) == W.Fork{b,run(code,l,m),run(code,r,m)} : W.Flow}:
  match code:
    case W.End{}:
      %end(l,m) : {W.Fork{b,_,r} == W.Fork{b,run(W.End{},l,m),run(W.End{},r,m)} : W.Flow}
      %end(r,m) : {W.Fork{b,run(W.End{},l,m),_} == W.Fork{b,run(W.End{},l,m),run(W.End{},r,m)} : W.Flow}
      {==}
    case W.Step{op,t}: {==}
    case W.Loop{a,t}: {==}
    case W.Block{a,t}: {==}
    case W.If32{a,b,t}: {==}
    case W.If64{a,b,t}: {==}
    case W.IfVoid{a,t}: {==}
    case W.IfElse{a,b,t}: {==}
    case W.Call{i,n,a,t}: {==}
