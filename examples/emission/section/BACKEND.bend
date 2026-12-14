import Base
import ./Capture.bend as C
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./Parts.bend as P
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def fields(+kind: Nat, +data: List<&2,Nat>) -> List<&2,Y.Field>:
  Y.Byte{kind} <> Y.name(data,Nil{})

def layout(+kind: Nat, +data: List<&2,Nat>) ->
  {Y.suffix(fields(kind,data)) == L.bytes(kind,data) : List<&2,Nat>}:
  {==}

def program(+fuel: Nat, +xs: List<&2,Nat>, +kind: Nat, +data: List<&2,Nat>,
            +ptr: Nat, +data_ptr: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,kind,data,ptr,data_ptr),m,fuel) ==
   Y.run(fields(kind,data),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,Nil{},0n,0n,
         Y.capacity(fields(kind,data)),m,fuel) : S.Value}:
  {==}

def Target.execution(xs,kind,data,ptr,data_ptr,m):
  +xs = xs
  +kind = kind
  +data = data
  +ptr = ptr
  +data_ptr = data_ptr
  +m = m
  +fs = fields(kind,data)
  +want = L.bytes(kind,data)
  +env = C.inputs(xs,kind,data)
  Y.certified(fs,Target.code(),Target.inputs(xs,kind,data,ptr,data_ptr),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,m,
    want,G.eval(C.tree(),env,S.Modulo{m}),program(10n,xs,kind,data,ptr,data_ptr,m),
    F.all(fs,ptr,m),layout(kind,data),
    R.returned(C.tree(),env,m,S.Buffer{xs,want},L.emit(xs,kind,data)))
