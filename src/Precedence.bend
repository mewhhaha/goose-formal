import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Binding.bend as B

# Source table padded by zero before and after the operator range.
def value(base: Nat, k: Nat, levels: List<&2,Nat>) -> Nat:
  match base k levels:
    case 1n+_ 0n _: 0n
    case 1n+b 1n+i xs: value(b,i,xs)
    case 0n _ Nil{}: 0n
    case 0n 0n x <> _: x
    case 0n 1n+i _ <> xs: value(0n,i,xs)

def sub(base: Nat, k: Nat) -> Nat:
  match base k:
    case 0n i: i
    case 1n+_ 0n: 0n
    case 1n+b 1n+i: sub(b,i)

# The upper guard uses the first excluded kind. A failing bounds
# check on the guarded load is observable as None.
def guarded(+base: Nat, +k: Nat, +xs: List<&2,Nat>) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,Nat.is_lt(k,base),Some{0n},
    Bool.pick(Maybe<&2,Nat>,Nat.is_lt(k,Nat.add(base,S.count(xs))),
      B.slot(sub(base,k),xs),Some{0n}))

def agree(+base: Nat, +k: Nat, +xs: List<&2,Nat>) ->
  {guarded(base,k,xs) == Some{value(base,k,xs)} : Maybe<&2,Nat>}:
  match base k xs:
    case 1n+_ 0n _: {==}
    case 1n+b 1n+i ys: agree(b,i,ys)
    case 0n 0n Nil{}: {==}
    case 0n 1n+_ Nil{}: {==}
    case 0n 0n x <> ys: {==}
    case 0n 1n x <> ys: agree(0n,0n,ys)
    case 0n 2n+i x <> ys: agree(0n,1n+i,ys)

def source(+base: Nat, kind: Z.Signed, xs: List<&2,Nat>) -> Nat:
  match kind:
    case Z.Negative{_}: 0n
    case Z.Nonnegative{k}: value(base,k,xs)

def machine(+base: Nat, kind: Z.Signed, xs: List<&2,Nat>) -> Maybe<&2,Nat>:
  match kind:
    case Z.Negative{_}: Some{0n}
    case Z.Nonnegative{k}: guarded(base,k,xs)

def Dispatch(+base: Nat, +a: List<&2,Nat>, +b: List<&2,Nat>) -> Type:
  @+kind:Z.Signed -> {machine(base,kind,b) == Some{source(base,kind,a)} : Maybe<&2,Nat>}

def dispatch(+base: Nat, +xs: List<&2,Nat>, +kind: Z.Signed) ->
  {machine(base,kind,xs) == Some{source(base,kind,xs)} : Maybe<&2,Nat>}:
  match kind:
    case Z.Negative{_}: {==}
    case Z.Nonnegative{k}: agree(base,k,xs)

# In precedence climbing a right child must pass minimum p+1. A
# left child may have the same precedence as its parent.
def accepts(right: Bool, p: Nat, +q: Nat) -> Bool:
  match right:
    case True{}: Nat.is_le(1n+p,q)
    case False{}: Nat.is_le(p,q)

def groups(right: Bool, p: Nat, q: Nat) -> Bool:
  match right:
    case True{}: Nat.is_lt(p,q)
    case False{}: Nat.is_le(p,q)

def strict(+p: Nat, +q: Nat) -> {Nat.is_le(1n+p,q) == Nat.is_lt(p,q) : Bool}:
  match p q:
    case 0n 0n: {==}
    case 1n+i 0n: {==}
    case 0n 1n: {==}
    case 0n 2n+j: {==}
    case 1n+i 1n+j: strict(i,j)

def Edge(+right: Bool, +p: Nat, +q: Nat) -> Type:
  {True{} == accepts(right,p,q) : Bool} & {True{} == groups(right,p,q) : Bool}

def edge(+right: Bool, +p: Nat, +q: Nat, +ok: {True{} == accepts(right,p,q) : Bool}) ->
  Edge(right,p,q):
  match right:
    case False{}: (ok,ok)
    case True{}: (ok,%strict(p,q) : {True{} == _ : Bool} ok)
