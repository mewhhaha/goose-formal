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

def fields(+module: List<&2,Nat>, +data: List<&2,Nat>, +index: Nat) -> List<&2,Y.Field>:
  Y.name(module,Y.name(data,[Y.Byte{0n},Y.Unsigned{index}]))

def layout(+module: List<&2,Nat>, +data: List<&2,Nat>, +index: Nat) ->
  {Y.suffix(fields(module,data,index)) == L.bytes(module,data,index) : List<&2,Nat>}:
  +a = P.unsigned(S.count(module))
  +b = P.unsigned(S.count(data))
  +last : List<&2,Nat> = 0n <> P.unsigned(index)
  %P.assoc(a,module,S.concat(b,S.concat(data,last))) :
    {_ == L.bytes(module,data,index) : List<&2,Nat>}
  %P.assoc(b,data,last) :
    {S.concat(S.concat(a,module),_) == L.bytes(module,data,index) : List<&2,Nat>}
  {==}

def program(+fuel: Nat, +xs: List<&2,Nat>, +module: List<&2,Nat>, +data: List<&2,Nat>, +index: Nat,
            +ptr: Nat, +module_ptr: Nat, +data_ptr: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,module,data,index,ptr,module_ptr,data_ptr),m,fuel) ==
   Y.run(fields(module,data,index),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,Nil{},0n,0n,
         Y.capacity(fields(module,data,index)),m,fuel) : S.Value}:
  {==}

def Target.execution(xs,module,data,index,ptr,module_ptr,data_ptr,m):
  +xs = xs
  +module = module
  +data = data
  +index = index
  +ptr = ptr
  +module_ptr = module_ptr
  +data_ptr = data_ptr
  +m = m
  +fs = fields(module,data,index)
  +want = L.bytes(module,data,index)
  +env = C.inputs(xs,module,data,index)
  Y.certified(fs,Target.code(),Target.inputs(xs,module,data,index,ptr,module_ptr,data_ptr),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,m,
    want,G.eval(C.tree(),env,S.Modulo{m}),program(10n,xs,module,data,index,ptr,module_ptr,data_ptr,m),
    F.all(fs,ptr,m),layout(module,data,index),
    R.returned(C.tree(),env,m,S.Buffer{xs,want},L.emit(xs,module,data,index)))
