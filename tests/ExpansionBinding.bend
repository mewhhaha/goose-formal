import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# Little endian, with n high ones. The low two bits of -3 are 01.
def bits(n: Nat) -> List<&2,Bool>:
  True{} <> False{} <> B.ones(n)

def high(n: Nat) -> {B.value(B.ones(n)) == Z.mask(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %high(k) : {1n+Z.twice(B.value(B.ones(k))) == 1n+Z.twice(_) : Nat}
      {==}

def residue(+n: Nat) ->
  {B.value(bits(n)) == S.difference(2n+n,0n,3n) : Nat}:
  %high(n) : {B.value(bits(n)) == 1n+Z.twice(Z.twice(_)) : Nat}
  {==}

def literal() ->
  {T.literal() == G.Compute{S.Minus{},False{},G.Integer{0n},G.Integer{3n}} : G.Expr}:
  {==}

# Keep the sign position symbolic to avoid materializing 2^64 in unary.
def safe(k: Nat) -> {S.safe(S.Minus{},2n+k,0n,3n) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

def negative(+k: Nat) ->
  {S.calculate_at(2n+k,S.Minus{},False{},S.Exact{},S.word(0n),S.word(3n)) ==
   S.word(B.value(bits(1n+k))) : S.Value}:
  %Equal.sym(Nat,B.value(bits(1n+k)),S.difference(3n+k,0n,3n),residue(1n+k)) :
    {S.calculate_at(2n+k,S.Minus{},False{},S.Exact{},S.word(0n),S.word(3n)) == S.word(_) : S.Value}
  %Equal.sym(Bool,S.safe(S.Minus{},2n+k,0n,3n),True{},safe(k)) :
    {S.checked(_,S.difference(3n+k,0n,3n)) == S.word(S.difference(3n+k,0n,3n)) : S.Value}
  {==}

def locals(x: Nat) -> W.Locals:
  W.SetAt{19n,W.Full32{x},W.BaseLocals{}}

def start(x: Nat) -> W.Flow:
  W.Run{locals(x),W.EmptyStack{},W.Plain{W.Saved{}}}

def operand(+x: Nat) ->
  {W.limited(A.take(2n,T.code(),W.End{}),start(x),0n,10n) ==
   W.Run{locals(x),W.Push{W.Pattern{bits(62n)},W.Push{W.Full32{x},W.EmptyStack{}}},W.Plain{W.Saved{}}} : W.Flow}:
  {==}

# These are bit and scalar equalities. No interpreter step for wrapping
# a Pattern or evaluation of the entire source comparison is assumed.
def round_trip() ->
  {S.truncate32(bits(62n)) == S.Good{S.Flags{bits(30n)}} : S.Value} &
  {S.widen32(S.truncate32(bits(62n))) == S.Good{S.Flags{bits(62n)}} : S.Value}:
  ({==},{==})

# Apply at n = 30 to the low 32 bits proved above.
def equality(+x: Nat,+n: Nat) ->
  {W.compare32(W.Eq32{},x,B.value(bits(n))) ==
   W.Flag{Nat.is_eq(x,S.difference(2n+n,0n,3n))} : W.Slot}:
  %residue(n) : {W.compare32(W.Eq32{},x,B.value(bits(n))) == W.Flag{Nat.is_eq(x,_)} : W.Slot}
  {==}
