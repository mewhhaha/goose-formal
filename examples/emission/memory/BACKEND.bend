import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./ImmediateMachine.bend as I
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./LebMachine.bend as H
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def fields(+opcode: Nat, +a: Nat, +x: Nat) -> List<&2,Y.Field>:
  [Y.Raw{[B.low(8n,opcode),H.digit(a)]},Y.Unsigned{x}]

def slow(writer: Y.Writer, +fuel: Nat, +xs: List<&2,Nat>, +opcode: Nat, +a: Nat, +x: Nat, +ptr: Nat, +m: Nat) -> S.Value:
  +fs = fields(opcode,a,x)
  Y.run(fs,writer,ptr,xs,Nil{},0n,0n,Y.capacity(fs),m,fuel)

def paths(writer: Y.Writer, +fuel: Nat, +xs: List<&2,Nat>, +opcode: Nat, +a: Nat, +x: Nat, +ptr: Nat, +m: Nat) -> S.Value:
  first : S.Value = S.Good{S.Buffer{xs,[B.low(8n,opcode),H.digit(a),H.low(x)]}}
  S.choose(S.bit(Nat.is_ge(x,128n)),slow(writer,fuel,xs,opcode,a,x,ptr,m),first)

def select(+writer: Y.Writer, +xs: List<&2,Nat>, +opcode: Nat, +a: Nat, +x: Nat, +ptr: Nat, +m: Nat,
           calls: Y.Calls(fields(opcode,a,x),writer,ptr,m)) ->
  {paths(writer,10n,xs,opcode,a,x,ptr,m) == S.Good{S.Buffer{xs,L.bytes(opcode,a,x)}} : S.Value}:
  checked = I.slow(fields(opcode,a,x),writer,ptr,xs,m,calls)
  I.memory(xs,B.low(8n,opcode),a,x,slow(writer,10n,xs,opcode,a,x,ptr,m),checked)

def program(+fuel: Nat, +xs: List<&2,Nat>, +opcode: Nat, +a: Nat, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,opcode,a,x,ptr),m,fuel) ==
   paths(Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},fuel,xs,opcode,a,x,ptr,m) : S.Value}:
  {==}

def Target.execution(xs,opcode,a,x,ptr,m):
  +xs = xs
  +opcode = opcode
  +a = a
  +x = x
  +ptr = ptr
  +m = m
  +fs = fields(opcode,a,x)
  +want : S.Atom = S.Buffer{xs,L.bytes(opcode,a,x)}
  +env = C.inputs(xs,opcode,a,x)
  I.link(Target.code(),Target.inputs(xs,opcode,a,x,ptr),m,paths(Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},10n,xs,opcode,a,x,ptr,m),
    G.eval(C.tree(),env,S.Modulo{m}),S.Good{want},program(10n,xs,opcode,a,x,ptr,m),
    select(Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},xs,opcode,a,x,ptr,m,F.all(fs,ptr,m)),
    R.returned(C.tree(),env,m,want,L.emit(xs,opcode,a,x)))
