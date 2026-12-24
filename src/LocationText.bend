import Base
import ./Bits.bend as B
import ./Semantics.bend as S

# The line and the column behind some bytes. A newline starts the first
# column of the next line, and every other byte is one column wide.
def line(xs: List<&2,Nat>,l: Nat) -> Nat:
  match xs:
    case Nil{}: l
    case +x <> +t:
      +l = l
      line(t,Bool.pick(Nat,Nat.is_eq(x,10n),1n+l,l))

def column(xs: List<&2,Nat>,c: Nat) -> Nat:
  match xs:
    case Nil{}: c
    case +x <> +t: column(t,Bool.pick(Nat,Nat.is_eq(x,10n),1n,1n+c))

# Some bytes from the middle of a text.
def part(+text: List<&2,Nat>,+start: Nat,+size: Nat) -> List<&2,Nat>: S.take_bytes(size,S.drop_bytes(start,text))

# A path, a colon, the line, a colon and the column. The numbers count
# the bytes that lead to the place, and both start at one.
def place(+path: List<&2,Nat>,+before: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(S.concat(S.concat(S.concat(path,[58n]),S.signed_digits(line(before,1n))),[58n]),S.signed_digits(column(before,1n)))
