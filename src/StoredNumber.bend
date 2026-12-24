import Base
import ./Bits.bend as B
import ./Decimal.bend as N
import ./Enlarge.bend as E
import ./FactRowCells.bend as Cells
import ./Semantics.bend as S
import ./TextRoom.bend as R

# A function that prints a number of a table prints its 64 bits. Its entry
# condition says that the row exists and that the number has no more bits.
def flag(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def flagged(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  %ok : {b == flag(_) : Bool}
  {==}

def never(no: {False{} == True{} : Bool}) -> Empty:
  E.conflict(no)

# The width stays a variable, so 2^64 is never written out.
def narrow(+k: Nat, +c: Nat, same: {S.sum(k,c,0n) == c : Nat}) -> {B.low(k,c) == c : Nat}:
  %same : {B.low(k,_) == _ : Nat}
  N.low(k,S.sum(k,c,0n),Cells.total(k,c,0n))

def Known(+inside: Bool, +c: Nat) -> Type:
  {inside == True{} : Bool} & {B.low(64n,c) == c : Nat}

# What the condition says about the row and its number.
def known(+inside: Bool, +c: Nat,
          ok: {S.choose(S.bit(inside),S.binary(S.Eq{},S.Exact{},
            S.calculate(S.Plus{},False{},S.Exact{},S.within(inside,S.word(c)),S.word(0n)),S.within(inside,S.word(c))),
            S.bit(False{})) == S.bit(True{}) : S.Value}) -> Known(inside,c):
  match inside:
    case False{}: Empty.absurd(Known(False{},c),never(flagged(False{},ok)))
    case True{}: ({==},narrow(64n,c,R.number(S.sum(64n,c,0n),c,flagged(Nat.is_eq(S.sum(64n,c,0n),c),ok))))
