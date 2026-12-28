import Base
import ./Semantics.bend as S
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

# A procedure uses held_ordinary even when the code is empty.
def held_ended(f: W.Flow, m: Nat, budget: Nat) ->
  {f == W.drive(~W.held_ordinary,~W.round_start,W.End{},f,m,10n,10n,budget) : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

# The same in a part that shows the present rows behind a kept address.
def seen_ended(f: W.Flow, m: Nat, budget: Nat) ->
  {f == W.drive(~W.held_seeing,~W.round_start,W.End{},f,m,10n,10n,budget) : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

# A read of a list, with the element that the compiled code loads apart from
# the test of its index.
def fetched(data: List<&2,Nat>, i: Nat) -> {S.within(Cmp.is_lt(Nat.cmp(i,S.count(data))),S.word(W.byte(data,i))) == S.fetch(data,i) : S.Value}:
  match data i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+j:
      {==}
    case h <> t 0n:
      {==}
    case h <> t 1n+j:
      fetched(t,j)
