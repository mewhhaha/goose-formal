import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Keep the size check even when the value in the successful branch
# is described by a total lookup. Missing bytes must still fault.
def checked(+data: List<&2,Nat>, +i: Nat) ->
  {S.within(Nat.is_lt(i,S.count(data)),S.word(S.cell(data,i))) == S.fetch(data,i) : S.Value}:
  match data i:
    case Nil{} 0n: {==}
    case Nil{} 1n++j: {==}
    case h <> t 0n: {==}
    case h <> t 1n++j: checked(t,j)

def value(+data: List<&2,Nat>, +i: Nat) ->
  {S.cell(data,i) == W.byte(data,i) : Nat}:
  match data i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> t 1n++j: value(t,j)
