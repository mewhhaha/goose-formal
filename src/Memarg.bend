import Base
import ./Bits.bend as B
import ./Immediate.bend as I
import ./LebWrite.bend as L
import ./Parts.bend as P
import ./Semantics.bend as S

# Scalar memory instructions carry their alignment immediately after
# the opcode. Vector instructions have a 0xfd prefix and a subopcode.
type Operation is Data:
  Scalar{opcode: Nat, align: Nat}
  Vector{code: Nat}

def bytes(op: Operation, offset: Nat) -> List<&2,Nat>:
  match op:
    case Scalar{tag, a}:
      tag <> B.low(7n,a) <> P.unsigned(offset)
    case Vector{n}:
      253n <> n <> 3n <> P.unsigned(offset)

def source(op: Operation, xs: List<&2,Nat>, x: Nat) -> S.Value:
  match op:
    case Scalar{tag, a}:
      I.done(I.mem(xs,S.word(tag),S.word(B.low(7n,a)),x))
    case Vector{n}:
      I.done(L.number(P.buffer(xs,[253n,n,3n]),x))

def correct(op: Operation, +xs: List<&2,Nat>, +x: Nat) ->
  {source(op,xs,x) == P.buffer(xs,bytes(op,x)) : S.Value}:
  match op:
    case Scalar{+tag, a}:
      +v = B.low(7n,a)
      +goal = P.buffer(xs,tag <> v <> P.unsigned(x))
      +path = I.mem(xs,S.word(tag),S.word(v),x)
      %Equal.sym(S.Value,path,goal,I.offset(xs,tag,v,x)) :
        {I.done(_) == goal : S.Value}
      {==}
    case Vector{n}:
      I.end(xs,[253n,n,3n],x)
