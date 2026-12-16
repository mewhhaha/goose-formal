import Base
import ./Semantics.bend as S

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

# Reuse predicate coverage for integer-valued functions. The result
# must be a successful word, then equality of magnitudes is reflected
# back into an equality of the original values.
def compare(observed: S.Value, expected: Nat) -> Maybe<&2, Bool>:
  match observed:
    case S.Good{S.Word{n}}:
      Some{Nat.is_eq(n, expected)}
    case _:
      None{}

def same(i: Nat) -> {compare(S.word(i), i) == Some{True{}} : Maybe<&2, Bool>}:
  match i:
    case 0n:
      {==}
    case 1n+n:
      same(n)

def Passed(result: Maybe<&2, Bool>) -> Type:
  match result:
    case Some{True{}}:
      Unit
    case _:
      Empty

def reflect(a: Nat, b: Nat, ok: Passed(Some{Nat.is_eq(a, b)})) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      match ok:
    case 1n+x 0n:
      match ok:
    case 1n+x 1n+y:
      %reflect(x, y, ok) : {1n+x == 1n+_ : Nat}
      {==}

def word(observed: S.Value, expected: Nat, ok: Passed(compare(observed, expected))) ->
  {observed == S.word(expected) : S.Value}:
  match observed:
    case S.Good{S.Word{n}}:
      %reflect(n, expected, ok) : {S.word(n) == S.word(_) : S.Value}
      {==}
    case S.Fault{}:
      match ok:
    case S.Good{S.Bit{b}}:
      match ok:
    case S.Good{S.Int{w, n}}:
      match ok:
    case S.Good{S.Float{w, n}}:
      match ok:
    case S.Good{S.Limit{sign, bits}}:
      match ok:
    case S.Good{S.Power{bits}}:
      match ok:
    case S.Good{S.Flags{bits}}:
      match ok:
    case S.Good{S.Table{rows}}:
      match ok:
    case S.Good{S.Row{cells}}:
      match ok:
    case S.Good{S.PendingRow{cells}}:
      match ok:
    case S.Good{S.EmptyRecord{}}:
      match ok:
    case S.Good{S.Field{key, value, rest}}:
      match ok:
    case S.Good{S.Buffer{start, xs}}:
      match ok:
    case S.Good{S.View{o, n, xs}}:
      match ok:
    case S.Good{S.Pair{a, b}}:
      match ok:

def checked(observed: Maybe<&2, Bool>, ok: {observed == Some{True{}} : Maybe<&2, Bool>}) ->
  Passed(observed):
  %Equal.sym(Maybe<&2, Bool>, observed, Some{True{}}, ok) : Passed(_)
  Unit{}

def always(+i: Nat) -> Bool:
  True{}

def words(~run: @+i:Nat -> S.Value, ~want: @+i:Nat -> Nat, count: Nat, +i: Nat,
  ok: Covered(~(+n => compare(run(n), want(n))), ~always, count, 0n)) ->
  {run(i) == S.word(want(i)) : S.Value}:
  word(run(i), want(i), checked(compare(run(i), want(i)),
    prove(~(+x => compare(run(x), want(x))), ~always, count, 0n, i, ok)))

# A prefix of proofs for any predicate, followed by one proof for
# all remaining indices. Useful for results with several constructors
# that would otherwise need a separate comparison and reflection lemma.
def Prefix(-P: Nat -> Type, n: Nat, +s: Nat) -> Type:
  match n:
    case 0n:
      @i:Nat -> P(Nat.add(s,i))
    case 1n+k:
      P(s) & Prefix(P,k,1n+s)

def prefix(-P: Nat -> Type, n: Nat, +s: Nat, i: Nat, ok: Prefix(P,n,s)) -> P(Nat.add(s,i)):
  match n i:
    case 0n j:
      ok(j)
    case 1n+k 0n:
      (a,_) = ok
      %zero(s) : P(_)
      a
    case 1n+k 1n+ +j:
      (_,t) = ok
      %step(s,j) : P(_)
      prefix(P,k,1n+s,j,t)
