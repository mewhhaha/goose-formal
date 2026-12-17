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
import ./Refine.bend as R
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
   MM.paths(L.operation(wide),Y.Procedure{Call.code(),Call.space(),base(wide)},fuel,xs,x,ptr,m) : S.Value}:
  match wide:
    case True{}:
      {==}
    case False{}:
      {==}

def Target.execution(xs,x,wide,ptr,m):
  +xs = xs
  +x = x
  +wide = wide
  +ptr = ptr
  +m = m
  +op = L.operation(wide)
  +env = C.inputs(xs,x,wide)
  +want : S.Atom = S.Buffer{xs,A.bytes(op,x)}
  I.link(Target.code(),Target.inputs(xs,x,wide,ptr),m,
    MM.paths(op,Y.Procedure{Call.code(),Call.space(),base(wide)},10n,xs,x,ptr,m),
    G.eval(C.tree(),env,S.Modulo{m}),S.Good{want},program(10n,xs,x,wide,ptr,m),
    MM.machine(op,Y.Procedure{Call.code(),Call.space(),base(wide)},xs,x,ptr,m,
      F.all_in(base(wide),MM.fields(op,x),ptr,m),layout(wide,x)),
    R.returned(C.tree(),env,m,want,L.emit(xs,x,wide)))
