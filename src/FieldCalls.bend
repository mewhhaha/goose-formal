import Base
import ./Bits.bend as B
import ./Fields.bend as Y
import ./LebCall.bend as Call
import ./LebMachine.bend as H
import ./Octet.bend as Octet
import ./Leb.bend as D
import ./Semantics.bend as S
import ./Wasm.bend as W

def checked(+base: W.Locals, +code: W.Code, +budget: Nat, +ptr: Nat, +m: Nat, +x: Nat,
            proof: {W.run_in(code,H.arguments_in(base,ptr,Nil{},B.low(64n,x)),m,10n,budget) ==
                    S.Good{S.Buffer{Nil{},D.encode(10n,B.low(64n,x))}} : S.Value}) ->
  Y.Obligation(Y.Unsigned{x},Y.Procedure{code,budget,base},ptr,m):
  proof

def all_in(+base: W.Locals, fs: List<&2,Y.Field>, +ptr: Nat, +m: Nat) -> Y.Calls(fs,Y.Procedure{Call.code(),Call.space(),base},ptr,m):
  match fs:
    case Nil{}:
      Unit{}
    case Y.Byte{x} <> rest:
      (Unit{},all_in(base,rest,ptr,m))
    case Y.Raw{data} <> rest:
      (Unit{},all_in(base,rest,ptr,m))
    case Y.Unsigned{+x} <> rest:
      (checked(base,Call.code(),Call.space(),ptr,m,x,Call.correct_in(base,Nil{},x,ptr,m)),all_in(base,rest,ptr,m))

def all(fs: List<&2,Y.Field>, +ptr: Nat, +m: Nat) ->
  Y.Calls(fs,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},ptr,m):
  all_in(W.BaseLocals{},fs,ptr,m)
