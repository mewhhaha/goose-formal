import Base
import ./ByteCursor.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# Four bytes in little-endian order. A short input returns zero and
# leaves the cursor in place, even when some bytes remain.
def result(+xs: List<&2, Nat>, +v: Nat, +ok: Bool) -> S.Atom:
  S.Pair{S.Pair{S.Word{Bool.pick(Nat,ok,B.word(xs,v),0n)},S.Bit{ok}},
    S.Word{Bool.pick(Nat,ok,Nat.add(v,4n),v)}}

def fits(+xs: List<&2, Nat>, +v: Nat) -> Bool:
  Cmp.is_le(Z.compare(Nat.add(v,4n),S.count(xs)))

def expected(+xs: List<&2, Nat>, +pos: Nat) -> S.Atom:
  +v = S.bits64(pos)
  result(xs,v,fits(xs,v))

law read_and_advance:
  for +xs: List<&2, Nat>
  for +pos: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(xs,pos),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,pos) == S.Good{expected(xs,pos)} : S.Value}
