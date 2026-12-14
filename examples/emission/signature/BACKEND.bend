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

def fields(+args: List<&2,Nat>, +results: List<&2,Nat>) -> List<&2,Y.Field>:
  Y.Byte{96n} <> Y.name(args,Y.name(results,Nil{}))

def layout(+args: List<&2,Nat>, +results: List<&2,Nat>) ->
  {Y.suffix(fields(args,results)) == L.bytes(args,results) : List<&2,Nat>}:
  {==}

def program(+fuel: Nat, +xs: List<&2,Nat>, +args: List<&2,Nat>, +results: List<&2,Nat>,
            +ptr: Nat, +args_ptr: Nat, +results_ptr: Nat, +m: Nat) ->
  {W.run_with(Target.code(),Target.inputs(xs,args,results,ptr,args_ptr,results_ptr),m,fuel) ==
   Y.run(fields(args,results),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,Nil{},0n,0n,
         Y.capacity(fields(args,results)),m,fuel) : S.Value}:
  {==}

def Target.execution(xs,args,results,ptr,args_ptr,results_ptr,m):
  +xs = xs
  +args = args
  +results = results
  +ptr = ptr
  +args_ptr = args_ptr
  +results_ptr = results_ptr
  +m = m
  +fs = fields(args,results)
  +want = L.bytes(args,results)
  +env = C.inputs(xs,args,results)
  Y.certified(fs,Target.code(),Target.inputs(xs,args,results,ptr,args_ptr,results_ptr),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,xs,m,
    want,G.eval(C.tree(),env,S.Modulo{m}),program(10n,xs,args,results,ptr,args_ptr,results_ptr,m),
    F.all(fs,ptr,m),layout(args,results),
    R.returned(C.tree(),env,m,S.Buffer{xs,want},L.emit(xs,args,results)))
