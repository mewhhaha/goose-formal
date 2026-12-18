import Base
import ./Wasm.bend as W
import ./SizeReturn.bend as R

# Optimized cc_image_type extracts a two-bit field with an immediate
# shift. The shift count uses five bits, including for counts above 31.
def read(n: Nat,v: Nat) -> W.Flow:
  body : W.Code = W.Step{W.Small32{n},W.Step{W.Shr32{},
    W.Step{W.Small32{3n},W.Step{W.And32{},W.End{}}}}}
  W.exec(body,W.push(W.Full32{v},W.BaseLocals{},W.EmptyStack{},R.state([])),0n)

def pair(v: Nat) -> W.Flow:
  W.push(W.Full32{v},W.BaseLocals{},W.EmptyStack{},R.state([]))

def hit() -> {read(2n,27n) == pair(2n) : W.Flow}:
  {==}

def wrapped() -> {read(34n,13n) == pair(3n) : W.Flow}:
  {==}

def adjacent() -> {read(4n,27n) == pair(1n) : W.Flow}:
  {==}
