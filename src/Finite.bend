import Base

# A round succeeds exactly if the model returns the specified bit.
def accept(observed: Maybe<&2, Bool>, expected: Bool, rest: Type) -> Type:
  match observed expected:
    case Some{True{}} True{}:
      rest
    case Some{False{}} False{}:
      rest
    case _ _:
      Empty

def hit(observed: Maybe<&2, Bool>, expected: Bool, -rest: Type, ok: accept(observed, expected, rest)) ->
  {observed == Some{expected} : Maybe<&2, Bool>}:
  match observed expected:
    case Some{True{}} True{}:
      {==}
    case Some{False{}} False{}:
      {==}
    case Some{True{}} False{}:
      match ok:
    case Some{False{}} True{}:
      match ok:
    case None{} _:
      match ok:

def more(observed: Maybe<&2, Bool>, expected: Bool, -rest: Type, ok: accept(observed, expected, rest)) -> rest:
  match observed expected:
    case Some{True{}} True{}:
      ok
    case Some{False{}} False{}:
      ok
    case Some{True{}} False{}:
      match ok:
    case Some{False{}} True{}:
      match ok:
    case None{} _:
      match ok:

# Reduce a prefix of the pointwise equality by computation. After
# count successful checks the remaining obligation is a universal
# proof for all inputs at least start + count. A mismatch yields Empty.
def Covered(~run: @+i:Nat -> Maybe<&2, Bool>, ~want: @+i:Nat -> Bool, count: Nat, +start: Nat) -> Type:
  match count:
    case 0n:
      @c:Nat -> {run(Nat.add(start, c)) == Some{want(Nat.add(start, c))} : Maybe<&2, Bool>}
    case 1n+n:
      accept(run(start), want(start), Covered(~run, ~want, n, 1n+start))

def zero(n: Nat) -> {n == Nat.add(n, 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+x:
      %zero(x) : {1n+x == 1n+_ : Nat}
      {==}

def step(a: Nat, b: Nat) -> {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+x:
      %step(x, b) : {2n+Nat.add(x, b) == 1n+_ : Nat}
      {==}

def prove(~run: @+i:Nat -> Maybe<&2, Bool>, ~want: @+i:Nat -> Bool, count: Nat, +start: Nat, +i: Nat,
  ok: Covered(~run, ~want, count, start)) ->
  {run(Nat.add(start, i)) == Some{want(Nat.add(start, i))} : Maybe<&2, Bool>}:
  match count i:
    case 0n x:
      ok(x)
    case 1n+n 0n:
      %zero(start) : {run(_) == Some{want(_)} : Maybe<&2, Bool>}
      hit(run(start), want(start), Covered(~run, ~want, n, 1n+start), ok)
    case 1n+n 1n+j:
      %step(start, j) : {run(_) == Some{want(_)} : Maybe<&2, Bool>}
      prove(~run, ~want, n, 1n+start, j, more(run(start), want(start), Covered(~run, ~want, n, 1n+start), ok))
