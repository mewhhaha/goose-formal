import Base
import ./Capture.bend as C
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./ImmediateMachine.bend as I
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./MemargMachine.bend as MM
import ./Memarg.bend as A
import ./Parts.bend as P
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def layout(+wide: Bool, +x: Nat) ->
  {MM.suffix(L.operation(wide),x) == A.bytes(L.operation(wide),x) : List<&2,Nat>}:
  match wide:
    case True{}:
      {==}
    case False{}:
      {==}

def base(wide: Bool) -> W.Locals:
  W.shared(Target.inputs(Nil{},0n,wide,0n))

def program(+fuel: Nat, +xs: List<&2,Nat>, +x: Nat, +wide: Bool, +ptr: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,x,wide,ptr),m,fuel) ==
   MM.paths(L.operation(wide),Y.Procedure{Call.code(),Call.space(),base(wide)},fuel,xs,L.offset(wide,x),ptr,m) : S.Value}:
  match wide:
    case True{}:
      {==}
    case False{}:
      {==}

# Prove the captured call for a raw word before instantiating the ABI
# conversion. This keeps the ten LEB rounds independent of bit extraction.
def raw_inputs(xs: List<&2,Nat>, n: Nat, wide: Bool) -> G.Env:
  G.Bind{2n,S.bit(wide),G.Bind{1n,S.word(n),G.Bind{0n,S.buffer(xs),G.EmptyEnv{}}}}

def evaluated(+xs: List<&2,Nat>, +n: Nat, +wide: Bool, +m: Nat) ->
  {G.eval(C.tree(),raw_inputs(xs,n,wide),S.Modulo{m}) ==
    P.buffer(xs,A.bytes(L.operation(wide),S.multiply(64n,n,L.stride(wide)))) : S.Value}:
  match wide:
    case True{}: User.call(xs,S.multiply(64n,n,8n),True{})
    case False{}: User.call(xs,S.multiply(64n,n,4n),False{})

def captured(+xs: List<&2,Nat>, +x: Nat, +wide: Bool, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,x,wide),S.Modulo{m}) ==
    P.buffer(xs,A.bytes(L.operation(wide),L.offset(wide,x))) : S.Value}:
  match wide:
    case True{}: evaluated(xs,S.bits64(x),True{},m)
    case False{}: evaluated(xs,S.bits64(x),False{},m)

def Target.execution(xs,x,wide,ptr,m):
  +xs = xs
  +x = x
  +wide = wide
  +ptr = ptr
  +m = m
  +op = L.operation(wide)
  +env = C.inputs(xs,x,wide)
  +y = L.offset(wide,x)
  +want : S.Atom = S.Buffer{xs,A.bytes(op,y)}
  I.link(Target.code(),Target.inputs(xs,x,wide,ptr),m,
    MM.paths(op,Y.Procedure{Call.code(),Call.space(),base(wide)},10n,xs,y,ptr,m),
    G.eval(C.tree(),env,S.Modulo{m}),S.Good{want},program(10n,xs,x,wide,ptr,m),
    MM.machine(op,Y.Procedure{Call.code(),Call.space(),base(wide)},xs,y,ptr,m,
      F.all_in(base(wide),MM.fields(op,y),ptr,m),layout(wide,y)),
    captured(xs,x,wide,m))
