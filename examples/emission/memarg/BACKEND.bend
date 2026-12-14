import Base
import ./Capture.bend as C
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./ImmediateMachine.bend as I
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./LebMachine.bend as H
import ./Memarg.bend as A
import ./Parts.bend as P
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def fields(op: A.Operation, x: Nat) -> List<&2,Y.Field>:
  match op:
    case A.Scalar{tag,a}:
      [Y.Raw{[tag,H.digit(a)]},Y.Unsigned{x}]
    case A.Vector{n}:
      [Y.Byte{253n},Y.Unsigned{n},Y.Unsigned{3n},Y.Unsigned{x}]

def slow(+op: A.Operation, writer: Y.Writer, fuel: Nat, xs: List<&2,Nat>, x: Nat, ptr: Nat, m: Nat) -> S.Value:
  +fs = fields(op,x)
  Y.run(fs,writer,ptr,xs,Nil{},0n,0n,Y.capacity(fs),m,fuel)

def paths(+op: A.Operation, writer: Y.Writer, fuel: Nat, +xs: List<&2,Nat>, +x: Nat, ptr: Nat, m: Nat) -> S.Value:
  match op:
    case A.Scalar{+tag,+a}:
      first = P.buffer(xs,[tag,H.digit(a),H.low(x)])
      S.choose(S.bit(Nat.is_ge(x,128n)),slow(op,writer,fuel,xs,x,ptr,m),first)
    case A.Vector{n}:
      slow(op,writer,fuel,xs,x,ptr,m)

def suffix(+op: A.Operation, x: Nat) -> List<&2,Nat>:
  match op:
    case A.Scalar{tag,a}:
      A.bytes(op,x)
    case A.Vector{n}:
      Y.suffix(fields(op,x))

def select(+op: A.Operation, +writer: Y.Writer, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat,
           calls: Y.Calls(fields(op,x),writer,ptr,m)) ->
  {paths(op,writer,10n,xs,x,ptr,m) == P.buffer(xs,suffix(op,x)) : S.Value}:
  match op:
    case A.Scalar{+tag,+a}:
      checked = I.slow(fields(op,x),writer,ptr,xs,m,calls)
      I.memory(xs,tag,a,x,slow(op,writer,10n,xs,x,ptr,m),checked)
    case A.Vector{n}:
      I.slow(fields(op,x),writer,ptr,xs,m,calls)

def layout(+wide: Bool, +x: Nat) ->
  {suffix(L.operation(wide),x) == A.bytes(L.operation(wide),x) : List<&2,Nat>}:
  match wide:
    case True{}:
      {==}
    case False{}:
      {==}

def base(wide: Bool) -> W.Locals:
  W.shared(Target.inputs(Nil{},0n,wide,0n))

def program(+fuel: Nat, +xs: List<&2,Nat>, +x: Nat, +wide: Bool, +ptr: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,x,wide,ptr),m,fuel) ==
   paths(L.operation(wide),Y.Procedure{Call.code(),Call.space(),base(wide)},fuel,xs,x,ptr,m) : S.Value}:
  match wide:
    case True{}:
      {==}
    case False{}:
      {==}

def machine(+op: A.Operation, +writer: Y.Writer, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat,
            calls: Y.Calls(fields(op,x),writer,ptr,m),
            ok: {suffix(op,x) == A.bytes(op,x) : List<&2,Nat>}) ->
  {paths(op,writer,10n,xs,x,ptr,m) == P.buffer(xs,A.bytes(op,x)) : S.Value}:
  %ok : {paths(op,writer,10n,xs,x,ptr,m) == P.buffer(xs,_) : S.Value}
  select(op,writer,xs,x,ptr,m,calls)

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
    paths(op,Y.Procedure{Call.code(),Call.space(),base(wide)},10n,xs,x,ptr,m),
    G.eval(C.tree(),env,S.Modulo{m}),S.Good{want},program(10n,xs,x,wide,ptr,m),
    machine(op,Y.Procedure{Call.code(),Call.space(),base(wide)},xs,x,ptr,m,
      F.all_in(base(wide),fields(op,x),ptr,m),layout(wide,x)),
    R.returned(C.tree(),env,m,want,L.emit(xs,x,wide)))
