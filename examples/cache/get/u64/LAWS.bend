import Base
import ./Bits.bend as Bits
import ./ByteCursor.bend as B
import ./ByteWord.bend as W
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# Two little-endian words. The low word may be consumed before the high
# word turns out to be missing, and then the cursor stays between them.
def result(+xs: List<&2, Nat>, +v: Nat, +one: Bool, +two: Bool) -> S.Atom:
  +w = Nat.add(v,4n)
  +ok = Bool.and(one,two)
  S.Pair{S.Pair{S.Word{Bool.pick(Nat,ok,Bits.join(32n,B.word(xs,v),B.word(xs,w)),0n)},S.Bit{ok}},
    S.Word{Bool.pick(Nat,one,Bool.pick(Nat,two,Nat.add(w,4n),w),v)}}

def expected(+xs: List<&2, Nat>, +pos: Nat) -> S.Atom:
  +v = S.bits64(pos)
  result(xs,v,W.fits(xs,v),W.fits(xs,Nat.add(v,4n)))

law read_and_advance:
  for +xs: List<&2, Nat>
  for +pos: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(xs,pos),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,pos) == S.Good{expected(xs,pos)} : S.Value}
