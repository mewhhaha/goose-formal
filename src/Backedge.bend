import Base
import ./Finite.bend as N
import ./Wasm.bend as W

def selected(+ls: W.Locals, +i: Nat, +j: Nat, b: Bool, p: {Nat.is_eq(i,j) == b : Bool}) ->
  {Bool.pick(W.Slot,b,W.get(ls,j),W.get(ls,i)) == W.get(ls,i) : W.Slot}:
  match b:
    case True{}:
      %N.reflect(i,j,%Equal.sym(Bool,Nat.is_eq(i,j),True{},p) : N.Passed(Some{_}) Unit{}) : {W.get(ls,_) == W.get(ls,i) : W.Slot}
      {==}
    case False{}:
      {==}

def view(+ls: W.Locals, +i: Nat, +key: Nat) ->
  {W.get(W.refresh(key,ls),i) == W.get(ls,i) : W.Slot}:
  selected(ls,i,key,Nat.is_eq(i,key),{==})

def found(a: W.Code, b: W.Code) -> W.Code:
  match a:
    case W.End{}:
      b
    case c:
      c

# These projections only suggest an invariant. Definitional equality
# with the execution of the entire encoded program is required below.
def body(code: W.Code) -> W.Code:
  match code:
    case W.End{}:
      W.End{}
    case W.Step{i,tail}:
      body(tail)
    case W.Call{i,arity,callee,tail}:
      body(tail)
    case W.Block{inner,tail}:
      found(body(inner),body(tail))
    case W.Loop{inner,tail}:
      inner
    case W.IfElse{yes,no,tail}:
      body(tail)
    case W.If32{yes,no,tail}:
      body(tail)
    case W.If64{yes,no,tail}:
      body(tail)
    case W.IfVoid{yes,tail}:
      body(tail)

law prefix_preserves:
  for n: Nat
  for +ls: W.Locals
  for +i: Nat
  {W.get(W.prefix(n,ls),i) == W.get(ls,i) : W.Slot}

def prefix_preserves(n,ls,i):
  match n:
    case 0n:
      {==}
    case 1n+j:
      +j = j
      %Equal.sym(W.Slot,W.get(W.prefix(j,ls),i),W.get(ls,i),prefix_preserves(j,ls,i)) :
        {Bool.pick(W.Slot,Nat.is_eq(i,j),W.get(ls,j),_) == W.get(ls,i) : W.Slot}
      selected(ls,i,j,Nat.is_eq(i,j),{==})
