import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Parts.bend as P
import ./Model.bend as Model

def width(count: Nat) -> Nat:
  S.count(P.unsigned(count))

def length(count: Nat, payload: Nat) -> Nat:
  Nat.add(S.bits64(payload),width(count))

def bytes(kind: Nat, count: Nat, n: Nat) -> List<&2,Nat>:
  B.low(8n,S.bits64(kind)) <> S.concat(P.unsigned(n),P.unsigned(count))

def permitted(payload: Nat) -> S.Value:
  S.bit(Bool.not(Z.high(32n,Nat.add(S.bits64(payload),10n))))

law emit:
  for +xs: List<&2,Nat>
  for +kind: Nat
  for +count: Nat
  for +payload: Nat
  for allowed: {permitted(payload) == S.bit(True{}) : S.Value}
  {Model.run(xs,kind,count,payload) ==
   S.Good{S.Buffer{xs,bytes(kind,count,length(count,payload))}} : S.Value}
