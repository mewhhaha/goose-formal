import Base

# A checked index may abort before the first access. The rest of the
# state, including prior effects, is opaque. The framed part is the
# guard itself. Each intervening operation must preserve its truth on
# normal return. A stopped operation never reaches the second access.
type Exit is Data:
  Next{state: Nat}
  Stopped{state: Nat}
  Bounds{state: Nat}

def guard(ok: Bool, s: Nat) -> Exit:
  match ok:
    case True{}: Next{s}
    case False{}: Bounds{s}

def then(r: Exit, more: Nat -> Exit) -> Exit:
  match r:
    case Next{s}: more(s)
    case Bounds{s}: Bounds{s}
    case Stopped{s}: Stopped{s}

def through(~step: Nat -> Nat -> Exit, writes: Nat, s: Nat) -> Exit:
  match writes:
    case 0n: step(0n,s)
    case 1n+ +k: then(step(1n+k,s),t => through(~step,k,t))

def pair(~step: Nat -> Nat -> Exit, writes: Nat, +ok: Bool, s: Nat) -> Exit:
  then(guard(ok,s),t => then(through(~step,writes,t),u => guard(ok,u)))

def once(~step: Nat -> Nat -> Exit, writes: Nat, ok: Bool, s: Nat) -> Exit:
  then(guard(ok,s),t => through(~step,writes,t))

def retained(+r: Exit) -> {then(r,u => guard(True{},u)) == r : Exit}:
  match r:
    case Next{_}: {==}
    case Bounds{_}: {==}
    case Stopped{_}: {==}

def Reuse(~step: Nat -> Nat -> Exit, +writes: Nat, +ok: Bool, +s: Nat) -> Type:
  {pair(~step,writes,ok,s) == once(~step,writes,ok,s) : Exit}

def reuse(~step: Nat -> Nat -> Exit, +writes: Nat, +ok: Bool, +s: Nat) ->
  Reuse(~step,writes,ok,s):
  match ok:
    case True{}: retained(through(~step,writes,s))
    case False{}: {==}

# An omitted pair of bounds denotes [0, length). This also covers
# empty slices. The check is before any access to a slice element.
def slice(+lo: Nat, +hi: Nat, +length: Nat, s: Nat) -> Exit:
  guard(Bool.and(Nat.is_le(lo,hi),Nat.is_le(hi,length)),s)

def reflexive(n: Nat) -> {True{} == Nat.is_le(n,n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: reflexive(k)

def zero(n: Nat) -> {True{} == Nat.is_le(0n,n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def Whole(+n: Nat, +s: Nat) -> Type:
  {slice(0n,n,n,s) == Next{s} : Exit}

def whole(+n: Nat, +s: Nat) -> Whole(n,s):
  %zero(n) : {guard(Bool.and(_,Nat.is_le(n,n)),s) == Next{s} : Exit}
  %reflexive(n) : {guard(_,s) == Next{s} : Exit}
  {==}
