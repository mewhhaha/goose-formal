import Base
import ./Bits.bend as B
import ./Immediate.bend as I
import ./Semantics.bend as S
import ./SignedConst.bend as K
import ./SignedOp.bend as O
import ./SignedWrite.bend as J

def bytes(x: Nat,wide: Bool) -> List<&2,Nat>:
  match wide:
    case True{}: 66n <> K.bytes(x)
    case False{}: 65n <> K.bytes(K.wide(x))

def source(+xs: List<&2,Nat>,+x: Nat,wide: Bool) -> S.Value:
  S.choose(S.bit(wide),I.done(K.source(xs,66n,x,J.small(x),J.digit(x))),
    I.done(K.branch32(xs,B.low(32n,x))))

def emitted(+xs: List<&2,Nat>,+x: Nat,+wide: Bool) ->
  {source(xs,x,wide) == S.Good{S.Buffer{xs,bytes(x,wide)}} : S.Value}:
  match wide:
    case True{}:
      %Equal.sym(S.Value,K.source(xs,66n,x,J.small(x),J.digit(x)),
        O.result(xs,66n,K.bytes(x)),K.emit64(xs,x)) :
        {I.done(_) == S.Good{S.Buffer{xs,bytes(x,True{})}} : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,K.branch32(xs,B.low(32n,x)),
        O.result(xs,65n,K.bytes(K.wide(x))),K.emit32(xs,x)) :
        {I.done(_) == S.Good{S.Buffer{xs,bytes(x,False{})}} : S.Value}
      {==}

def opcode(wide: Bool) -> Nat:
  Bool.pick(Nat,wide,124n,106n)

def addition(+v: Nat,+wide: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,Nat.is_ne(v,0n),S.append(bytes(v,wide),opcode(wide)),Nil{})

def optional(+xs: List<&2,Nat>,+ok: Bool,+ds: List<&2,Nat>) ->
  {S.choose(S.bit(ok),S.Good{S.Buffer{xs,ds}},S.buffer(xs)) ==
   S.Good{S.Buffer{xs,Bool.pick(List<&2,Nat>,ok,ds,Nil{})}} : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}
