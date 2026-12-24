import Base
import ./Wasm.bend as W

# An empty block behind a round adds nothing to its outcome. The arms of a
# branch leave such blocks behind, and the runner only removes one when it
# knows the outcome.
def ended(f: W.Flow, m: Nat, budget: Nat) -> {f == W.looped_within(W.End{},f,m,budget) : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}
