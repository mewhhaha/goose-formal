import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

def offset(+x: Nat,+size: Nat) -> Nat:
  past = Cmp.is_gt(Z.compare(S.sum(64n,x,16n),size))
  Bool.pick(Nat,past,S.difference(64n,size,16n),x)

def start(chunk: Nat,size: Nat) -> Nat:
  offset(S.multiply(64n,S.bits64(chunk),16n),S.bits64(size))

# Full chunks start at chunk * 16. The last partial chunk backs up
# to cover the last 16 bytes, overlapping the preceding chunk.
law window:
  for +chunk: Nat
  for +size: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(chunk,size),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(chunk,size) == S.word(start(chunk,size)) : S.Value}
