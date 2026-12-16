import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def nth(xs: List<&2,Nat>, i: Nat) -> Nat:
  match xs i:
    case Nil{} _: 0n
    case h <> t 0n: h
    case h <> t 1n+j: nth(t,j)

def value(xs: List<&2,Nat>, +i: Nat, end: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_ge(Z.compare(i,end)),0n,nth(xs,i))

def peek(xs: List<&2,Nat>, at: Nat, end: Nat, off: Nat) -> Nat:
  value(xs,S.sum(64n,at,S.bits64(off)),end)

law lookahead:
  for +xs: List<&2,Nat>
  for +at: Nat
  for +end: Nat
  for +off: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,at,end,off),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,at,end,off) == S.word(peek(xs,at,end,off)) : S.Value}
