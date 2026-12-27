import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Token.bend as T

def report(token: Nat, a: S.Value, b: S.Value, c: S.Value) -> S.Value:
  S.bind(S.apply(~S.splice,S.apply(~S.splice,S.apply(~S.splice,S.buffer(Nil{}),a),b),c),
    +v => S.apply(~S.pair,S.apply(~S.pair,S.word(token),S.argument(v)),S.bit(True{})))

def message(token: Nat, left: List<&2,Nat>, middle: S.Value, right: List<&2,Nat>) -> S.Value:
  report(token,S.part(S.view(left)),S.part(middle),S.part(S.view(right)))

# The call receives the original token and the three pieces in order.
# A missing name contributes the empty slice, including for negative IDs.
law text:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +token: Nat
  for +left: List<&2,Nat>
  for +i: Nat
  for +right: List<&2,Nat>
  {Model.run(data,rows,token,left,i,right) == message(token,left,T.expected(data,rows,i),right) : S.Value}
