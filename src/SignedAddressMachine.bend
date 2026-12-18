import Base
import ./Bits.bend as B
import ./LebWrite.bend as P
import ./Semantics.bend as S
import ./SignedAddress.bend as A
import ./SignedConstMachine.bend as M
import ./Wasm.bend as W

def paths(xs: List<&2,Nat>,x: Nat,wide: Bool) -> S.Value:
  match wide:
    case True{}: M.paths64(xs,x)
    case False{}: M.paths32(xs,x)

def emitted(+xs: List<&2,Nat>,+x: Nat,+wide: Bool) ->
  {paths(xs,x,wide) == S.Good{S.Buffer{xs,A.bytes(x,wide)}} : S.Value}:
  match wide:
    case True{}: M.emitted64(xs,x)
    case False{}: M.emitted32(xs,x)

# Extract either direct call without depending on the assigned function
# indices. The execution proof checks the entire intervening sequence.
def first(code: W.Code,one: Bool) -> W.Code:
  match code:
    case W.Block{body,_}: first(body,one)
    case W.Step{_,rest}: first(rest,one)
    case W.Call{_,_,body,rest}:
      Bool.pick(W.Code,one,body,first(rest,True{}))
    case _: W.End{}

def skip(+xs: List<&2,Nat>,+v: Nat,+ds: List<&2,Nat>) ->
  {S.choose(S.bit(Nat.is_eq(v,0n)),S.buffer(xs),S.Good{S.Buffer{xs,ds}}) ==
   S.Good{S.Buffer{xs,Bool.pick(List<&2,Nat>,Nat.is_ne(v,0n),ds,Nil{})}} : S.Value}:
  match v:
    case 0n: {==}
    case 1n+n: {==}

def combined(+xs: List<&2,Nat>,+v: Nat,+wide: Bool,+a: S.Value,+b: S.Value,
             left: {a == S.Good{S.Buffer{xs,A.bytes(v,wide)}} : S.Value},
             right: {b == S.Good{S.Buffer{Nil{},[A.opcode(wide)]}} : S.Value}) ->
  {S.choose(S.bit(Nat.is_eq(v,0n)),S.buffer(xs),S.apply(~S.splice,a,b)) ==
   S.Good{S.Buffer{xs,A.addition(v,wide)}} : S.Value}:
  +ds = A.bytes(v,wide)
  +op = A.opcode(wide)
  +test = S.bit(Nat.is_eq(v,0n))
  +goal : S.Value = S.Good{S.Buffer{xs,A.addition(v,wide)}}
  %Equal.sym(S.Value,a,S.Good{S.Buffer{xs,ds}},left) :
    {S.choose(test,S.buffer(xs),S.apply(~S.splice,_,b)) == goal : S.Value}
  %Equal.sym(S.Value,b,S.Good{S.Buffer{Nil{},[op]}},right) :
    {S.choose(test,S.buffer(xs),S.apply(~S.splice,S.Good{S.Buffer{xs,ds}},_)) == goal : S.Value}
  %P.last(ds,op) :
    {S.choose(test,S.buffer(xs),S.Good{S.Buffer{xs,_}}) == goal : S.Value}
  skip(xs,v,S.append(ds,op))
