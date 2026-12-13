import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# The return byte defaults to zero. A zero byte in the input is still
# a successful read. Only that success bit determines the next position.
def byte(xs: List<&2, Nat>, i: Nat) -> Nat:
  match xs i:
    case Nil{} _:
      0n
    case h <> t 0n:
      h
    case h <> t 1n+n:
      byte(t, n)

def fits(xs: List<&2, Nat>, i: Nat) -> Bool:
  Nat.is_le(1n+i, S.count(xs))

def result(+xs: List<&2, Nat>, +i: Nat, v: Nat, +ok: Bool) -> S.Atom:
  position = Bool.pick(Nat, ok, 1n+i, i)
  S.Pair{S.Pair{S.Word{v}, S.Bit{ok}}, S.Pair{S.View{0n, S.count(xs), xs}, S.Word{position}}}

def expected(+xs: List<&2, Nat>, +i: Nat) -> S.Atom:
  result(xs, i, byte(xs, i), fits(xs, i))

law read_and_advance:
  for +xs: List<&2, Nat>
  for +i: Nat
  {Model.run(xs, i) == S.Good{expected(xs, i)} : S.Value}
