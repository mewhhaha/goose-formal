import Base
import ./Bits.bend as B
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

def fields(+data: List<&2,Nat>, +kind: Nat, +index: Nat) -> List<&2,Y.Field>:
  Y.name(data,[Y.Byte{kind},Y.Unsigned{index}])

def layout(+data: List<&2,Nat>, +kind: Nat, +index: Nat) ->
  {Y.suffix(fields(data,kind,index)) == L.bytes(data,kind,index) : List<&2,Nat>}:
  %P.assoc(P.unsigned(S.count(data)),data,B.low(8n,kind) <> P.unsigned(index)) :
    {_ == L.bytes(data,kind,index) : List<&2,Nat>}
  {==}

def program(+fuel: Nat, +xs: List<&2,Nat>, +data: List<&2,Nat>, +kind: Nat, +index: Nat,
            +ptr: Nat, +data_ptr: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,data,kind,index,ptr,data_ptr),m,fuel) ==
   Y.run(fields(data,kind,index),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,Nil{},0n,0n,
         Y.capacity(fields(data,kind,index)),m,fuel) : S.Value}:
  {==}

def Target.execution(xs,data,kind,index,ptr,data_ptr,m):
  +xs = xs
  +data = data
  +kind = kind
  +index = index
  +ptr = ptr
  +data_ptr = data_ptr
  +m = m
  +fs = fields(data,kind,index)
  +want = L.bytes(data,kind,index)
  +env = C.inputs(xs,data,kind,index)
  Y.certified(fs,Target.code(),Target.inputs(xs,data,kind,index,ptr,data_ptr),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,m,
    want,G.eval(C.tree(),env,S.Modulo{m}),program(10n,xs,data,kind,index,ptr,data_ptr,m),
    F.all(fs,ptr,m),layout(data,kind,index),
    R.returned(C.tree(),env,m,S.Buffer{xs,want},L.emit(xs,data,kind,index)))
