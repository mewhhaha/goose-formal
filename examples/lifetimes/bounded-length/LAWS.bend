import Base
import ./ByteCursor.bend as B
import ./ByteWord.bend as W
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# The length that was read, and whether it lies between two signed
# bounds. A short input gives zero, fails and leaves the cursor in place.
# A length outside the bounds still moves the cursor past its four bytes.
def value(+xs: List<&2, Nat>, +v: Nat, ok: Bool) -> Nat:
  Bool.pick(Nat,ok,B.word(xs,v),0n)

def within(+n: Nat, +min: Nat, +max: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(n,min)),Cmp.is_le(Z.compare(n,max)))

def result(+xs: List<&2, Nat>, +v: Nat, +min: Nat, +max: Nat, +ok: Bool) -> S.Atom:
  +n = value(xs,v,ok)
  S.Pair{S.Pair{S.Word{n},S.Bit{Bool.and(ok,within(n,min,max))}},S.Word{Bool.pick(Nat,ok,Nat.add(v,4n),v)}}

def expected(+xs: List<&2, Nat>, +pos: Nat, +min: Nat, +max: Nat) -> S.Atom:
  +v = S.bits64(pos)
  result(xs,v,S.bits64(min),S.bits64(max),W.fits(xs,v))

law read_length:
  for +xs: List<&2, Nat>
  for +pos: Nat
  for +min: Nat
  for +max: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(xs,pos,min,max),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,pos,min,max) == S.Good{expected(xs,pos,min,max)} : S.Value}
