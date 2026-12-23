import Base
import ./Bits.bend as Bits
import ./ByteCursor.bend as B
import ./ByteWord.bend as W
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# The same four bytes as the unsigned read, with bit 31 as the sign.
def signed(x: Nat) -> Nat:
  Bits.extend(31n,32n,x)

def result(+xs: List<&2, Nat>, +v: Nat, +ok: Bool) -> S.Atom:
  S.Pair{S.Pair{S.Word{Bool.pick(Nat,ok,signed(B.word(xs,v)),0n)},S.Bit{ok}},
    S.Word{Bool.pick(Nat,ok,Nat.add(v,4n),v)}}

def expected(+xs: List<&2, Nat>, +pos: Nat) -> S.Atom:
  +v = S.bits64(pos)
  result(xs,v,W.fits(xs,v))

law read_and_advance:
  for +xs: List<&2, Nat>
  for +pos: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(xs,pos),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,pos) == S.Good{expected(xs,pos)} : S.Value}
