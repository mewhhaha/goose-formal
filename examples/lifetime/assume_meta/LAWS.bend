import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S

def join(a: Nat, b: Nat) -> Nat:
  B.word_or(64n,a,b)

# The state can overlap another field. The operation is bitwise OR.
def pack(frame: Nat, query: Nat, flag: Bool, state: Nat) -> Nat:
  left = B.low(64n,B.shift(6n,frame))
  right = B.low(64n,B.shift(3n,query))
  join(join(join(left,right),Bool.pick(Nat,flag,4n,0n)),state)

law meta:
  for +frame: Nat
  for +query: Nat
  for +flag: Bool
  for +state: Nat
  for ok: {G.eval(R.entry(),C.inputs(frame,query,flag,state),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(frame,query,flag,state) == S.word(B.low(32n,pack(frame,query,flag,state))) : S.Value}
