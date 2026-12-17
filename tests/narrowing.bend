import Base
import ./Bits.bend as B
import ./Goose.bend as G
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# Check the thresholds symbolically so no proof expands 2^32 unary digits.
def next(+x: Nat) -> {Nat.is_lt(x,1n+x) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+y: next(y)

def last(+w: Nat) ->
  {S.checked_narrow(S.Word{w},S.Word{Z.mask(w)}) == S.word(Z.mask(w)) : S.Value}:
  %next(Z.mask(w)) :
    {S.checked_narrow(S.Word{w},S.Word{Z.mask(w)}) == S.within(_,S.word(Z.mask(w))) : S.Value}
  %Z.within(w,Z.mask(w)) :
    {S.checked_narrow(S.Word{w},S.Word{Z.mask(w)}) == S.within(_,S.word(Z.mask(w))) : S.Value}
  {==}

def past(+w: Nat) ->
  {S.checked_narrow(S.Word{w},S.Word{Z.weight(w)}) == S.Fault{} : S.Value}:
  %R.same(Z.weight(w)) :
    {S.checked_narrow(S.Word{w},S.Word{Z.weight(w)}) == S.within(_,S.word(Z.weight(w))) : S.Value}
  %Z.within(w,Z.weight(w)) :
    {S.checked_narrow(S.Word{w},S.Word{Z.weight(w)}) == S.within(_,S.word(Z.weight(w))) : S.Value}
  {==}

def truncated(+w: Nat) -> {B.low(w,B.shift(w,1n)) == 0n : Nat}:
  match w:
    case 0n:
      {==}
    case 1n+n:
      +n = n
      +x = B.shift(n,1n)
      %B.low_step(n,Z.twice(x)) : {_ == 0n : Nat}
      %Equal.sym(Bool,B.odd(Z.twice(x)),False{},B.even(x)) :
        {B.push(_,B.low(n,B.half(Z.twice(x)))) == 0n : Nat}
      %Equal.sym(Nat,B.half(Z.twice(x)),x,B.halve(x)) :
        {B.push(False{},B.low(n,_)) == 0n : Nat}
      %Equal.sym(Nat,B.low(n,x),0n,truncated(n)) :
        {B.push(False{},_) == 0n : Nat}
      {==}

def cast(n: Nat, policy: S.Policy) -> S.Value:
  G.eval(G.CheckedNarrow{32n,G.Integer{n}},G.EmptyEnv{},policy)

def checked(+n: Nat) -> {cast(n,S.Exact{}) == S.checked_narrow(S.Word{32n},S.Word{n}) : S.Value}:
  {==}

def compiled(+n: Nat, m: Nat) ->
  {cast(n,S.Modulo{m}) == S.word(B.low(32n,n)) : S.Value}:
  {==}

def wraps_at_limit(+w: Nat) -> {B.low(w,Z.weight(w)) == 0n : Nat}:
  %B.unit_weight(w) : {B.low(w,_) == 0n : Nat}
  truncated(w)
