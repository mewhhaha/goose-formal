import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./MemoField.bend as F
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Reading the low end of a compact count agrees with decoding the
# whole list first. Truncation pads short lists with zeroes.
def low(+n: Nat,+xs: List<&2,Bool>) ->
  {B.low(n,B.value(xs)) == B.value(B.truncate(n,xs)) : Nat}:
  Equal.cong(List<&2,Bool>,Nat,bs => B.value(bs),
    B.digits(n,B.value(xs)),B.truncate(n,xs),F.again(n,xs))

# Goose first narrows the count to a byte, then masks with 7.
# Wasm masks the resulting shift count again with 31.
def count(+xs: List<&2,Bool>) ->
  {B.low(5n,B.masked(8n,B.value(B.truncate(8n,xs)),7n)) ==
     B.value(B.truncate(3n,xs)) : Nat}:
  +byte = B.value(B.truncate(8n,xs))
  %low(3n,xs) : {B.low(5n,B.masked(8n,byte,7n)) == _ : Nat}
  %M.lower(3n,5n,B.value(xs)) : {B.low(5n,B.masked(8n,byte,7n)) == _ : Nat}
  %Equal.sym(Nat,B.low(8n,B.value(xs)),byte,low(8n,xs)) :
    {B.low(5n,B.masked(8n,byte,7n)) == B.low(3n,_) : Nat}
  %M.retain(3n,2n,byte) : {B.low(5n,B.masked(8n,byte,7n)) == _ : Nat}
  %M.low_mask(3n,5n,byte) : {B.low(5n,B.masked(8n,byte,7n)) == B.low(5n,_) : Nat}
  {==}

# Dropping the high 24 bits after the shift also discards every bit
# removed by the intermediate truncation to 32 bits.
def shift(+a: Nat,+xs: List<&2,Bool>) ->
  {S.word(B.low(8n,B.low(32n,B.shift(B.low(5n,B.masked(8n,B.value(B.truncate(8n,xs)),7n)),a)))) ==
   S.word(B.low(8n,B.shift(B.value(B.truncate(3n,xs)),a))) : S.Value}:
  +k = B.low(5n,B.masked(8n,B.value(B.truncate(8n,xs)),7n))
  %count(xs) : {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(B.low(8n,B.shift(_,a))) : S.Value}
  %M.lower(8n,24n,B.shift(k,a)) :
    {S.word(B.low(8n,B.low(32n,B.shift(k,a)))) == S.word(_) : S.Value}
  {==}

# Prove the instruction sequence for any final SLEB group. The
# specialization to -5 then compares code without expanding the byte.
def code(top: Nat) -> W.Code:
  W.Step{W.ReadSP{},
    W.Step{W.Set{2n},
    W.Block{W.Step{W.Get{0n},
    W.Step{W.Mask32{},
    W.Step{W.And32{},
    W.Step{W.Negative32{[], top},
    W.Step{W.Mask32{},
    W.Step{W.And32{},
    W.Step{W.Small32{7n},
    W.Step{W.And32{},
    W.Step{W.Shl32{},
    W.Step{W.Mask32{},
    W.Step{W.And32{},
    W.Step{W.Set{1n},
    W.Step{W.Br{0n},
    W.End{}}}}}}}}}}}}}},
    W.Step{W.Get{2n},
    W.Step{W.WriteSP{},
    W.Step{W.Get{1n},
    W.End{}}}}}}}

def execute(+a: Nat,m: Nat,+top: Nat) ->
  {W.run(code(top),Target.inputs(a),m) ==
   S.word(B.low(8n,B.shift(B.value(B.truncate(3n,B.expand(W.negative32([],top),32n))),a))) : S.Value}:
  shift(a,B.expand(W.negative32([],top),32n))

def Target.execution(a,m):
  execute(a,m,59n)
