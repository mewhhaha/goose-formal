import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Slices.bend as V
import ./Wasm.bend as W

# Facts shared by loops over byte slices. The index is the number
# of bytes already consumed, even when the remaining suffix is empty.
def done(+i: Nat, +xs: List<&2,Nat>, end: Q.After(i,xs,Nil{})) ->
  {Nat.is_ge(i,S.count(xs)) == True{} : Bool}:
  match i xs:
    case 0n +data:
      %Equal.sym(List<&2,Nat>,data,Nil{},end) :
        {Nat.is_ge(0n,S.count(_)) == True{} : Bool}
      {==}
    case 1n+j Nil{}:
      match end:
    case 1n+j h <> tail:
      done(j,tail,end)

def Read(+i: Nat, +xs: List<&2,Nat>, x: Nat, rest: List<&2,Nat>) -> Type:
  {Nat.is_ge(i,S.count(xs)) == False{} : Bool} &
  {Nat.is_lt(i,S.count(xs)) == True{} : Bool} &
  {Nat.is_le(1n+i,S.count(xs)) == True{} : Bool} &
  {W.byte(xs,i) == x : Nat} & Q.After(1n+i,xs,rest)

def read(+i: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>,
         at: Q.After(i,xs,x <> rest)) -> Read(i,xs,x,rest):
  match i xs:
    case 0n +data:
      %Equal.sym(List<&2,Nat>,data,x <> rest,at) : Read(0n,_,x,rest)
      ({==},{==},V.empty(S.count(rest)),{==},{==})
    case 1n+j Nil{}:
      match at:
    case 1n+j h <> tail:
      read(j,tail,x,rest,at)

def packed(ptr: Nat, +xs: List<&2,Nat>) -> W.Slot:
  W.Packed{ptr,S.count(xs),xs}

def run(+remaining: Nat, +ops: W.Code, ls: W.Locals, +m: Nat) -> W.Flow:
  step = W.scheduled(remaining,ops,ls,W.Plain{W.Saved{}},m)
  W.rounds(remaining,ops,step,m)

def ended_in(f: W.Flow, m: Nat, limit: Nat, budget: Nat) -> {W.limited_in(W.End{},f,m,limit,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}:
      {==}
    case W.Jump{d,ls,s}:
      {==}
    case W.Exited{v,s}:
      {==}
    case W.Fork{b,x,y}:
      {==}
    case W.Trap{}:
      {==}

def ended_with(f: W.Flow, m: Nat, limit: Nat) -> {W.limited(W.End{},f,m,limit) == f : W.Flow}:
  ended_in(f,m,limit,W.scratch())

def ended(f: W.Flow, m: Nat) -> {W.exec(W.End{},f,m) == f : W.Flow}:
  ended_with(f,m,10n)
