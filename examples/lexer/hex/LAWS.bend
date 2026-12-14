import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# Zero denotes an invalid digit. Every valid result is stored one
# higher to distinguish the digit '0' from the signed sentinel -1.
def code(+c: Nat) -> Nat:
  Bool.pick(Nat,Bool.and(Nat.is_le(48n,c),Nat.is_lt(c,58n)),1n+Nat.sub(c,48n),
    Bool.pick(Nat,Bool.and(Nat.is_le(65n,c),Nat.is_lt(c,71n)),11n+Nat.sub(c,65n),
      Bool.pick(Nat,Bool.and(Nat.is_le(97n,c),Nat.is_lt(c,103n)),11n+Nat.sub(c,97n),0n)))

def digit(n: Nat) -> S.Atom:
  match n:
    case 0n:
      S.Limit{True{},0n}
    case 1n+d:
      S.Word{d}

law hexadecimal:
  for +c: Nat
  {Model.run(c) == S.Good{digit(code(c))} : S.Value}
