import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z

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

# The place of a token of a file. A file's row starts with the place of its
# path in the text, the length of the path and the place of its first
# byte. A token's row has the token's place, a signed 32-bit number.
def written(+text: List<&2,Nat>,+file: List<&2,Nat>,+token: List<&2,Nat>) -> List<&2,Nat>:
  +start = S.cell(file,2n)
  place(part(text,S.cell(file,0n),S.cell(file,1n)),part(text,start,Nat.sub(B.extend(31n,32n,S.cell(token,1n)),start)))

# The bytes of "<unknown>" and "<source>".
def UNKNOWN() -> List<&2,Nat>: [60n,117n,110n,107n,110n,111n,119n,110n,62n]
def SOURCE() -> List<&2,Nat>: [60n,115n,111n,117n,114n,99n,101n,62n]

# What is written for a token number, which is a signed word. The sixth
# column of a token's row is the number of its file.
def described(+text: List<&2,Nat>,+files: List<&2,List<&2,Nat>>,+tokens: List<&2,List<&2,Nat>>,+t: Nat) -> List<&2,Nat>:
  +token = S.row_at(tokens,t)
  +file = S.cell(token,6n)
  Bool.pick(List<&2,Nat>,Bool.or(Cmp.is_lt(Z.compare(t,0n)),Cmp.is_ge(Z.compare(t,S.rows(tokens)))),UNKNOWN(),
    Bool.pick(List<&2,Nat>,Cmp.is_lt(Z.compare(file,S.rows(files))),written(text,S.row_at(files,file),token),SOURCE()))
