import Base
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

# What the source and its model do with the rounded value: name it, name its bytes and
# append them behind the opcode. A NaN stops at the first step.
def after(+xs: List<&2,Nat>, +v: S.Value) -> S.Value:
  +opened : S.Value = S.Good{S.Buffer{xs,[67n]}}
  S.bind(v,+a => S.bind(S.float_bytes(a),+b => S.chain(S.seq(b,S.bind(S.apply(~S.splice,opened,b),+out => out)),+out => out)))

def yes(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},T.yes(S.bit(False{}),ok))

def rounded(+ok: Bool, +x: Nat) -> S.Value:
  S.choose(S.bit(ok),S.f32(S.demoted64(x)),S.Fault{})

def answer(+xs: List<&2,Nat>, +x: Nat) -> S.Atom:
  S.Buffer{xs,67n <> S.byte_image(4n,S.demoted64(x))}

def modelled(+xs: List<&2,Nat>, +x: Nat) -> {Model.run(xs,x) == after(xs,rounded(S.ordered64(x),x)) : S.Value}:
  {==}

def L.emit(xs,x,ok):
  +xs = xs
  +x = x
  %Equal.sym(S.Value,Model.run(xs,x),after(xs,rounded(S.ordered64(x),x)),modelled(xs,x)) : {_ == S.Good{answer(xs,x)} : S.Value}
  %Equal.sym(Bool,S.ordered64(x),True{},yes(S.ordered64(x),ok)) :
    {after(xs,rounded(_,x)) == S.Good{answer(xs,x)} : S.Value}
  {==}

def Safety.total(xs,x,ok):
  +xs = xs
  +x = x
  (answer(xs,x),L.emit(xs,x,ok))

# Zero is a number, so the condition can hold.
def Safety.satisfiable():
  (Nil{},(0n,{==}))
