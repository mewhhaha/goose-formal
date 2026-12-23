import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model
import ./Wasm.bend as W
import ./Requires.bend as Requires
import ./Capture.bend as C
import ./Goose.bend as G

# The byte is zero-extended and the flag is separate from its value.
# Only a successful read moves the cursor, and by exactly one byte.
def result(+xs: List<&2, Nat>, +v: Nat, +ok: Bool) -> S.Atom:
  S.Pair{S.Pair{S.Word{Bool.pick(Nat,ok,W.byte(xs,v),0n)},S.Bit{ok}},
    S.Word{Bool.pick(Nat,ok,Nat.add(v,1n),v)}}

def inside(+xs: List<&2, Nat>, +v: Nat) -> Bool:
  Cmp.is_lt(Z.compare(v,S.count(xs)))

def expected(+xs: List<&2, Nat>, +pos: Nat) -> S.Atom:
  +v = S.bits64(pos)
  result(xs,v,inside(xs,v))

law read_and_advance:
  for +xs: List<&2, Nat>
  for +pos: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(xs,pos),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,pos) == S.Good{expected(xs,pos)} : S.Value}
