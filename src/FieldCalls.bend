import Base
import ./Bits.bend as B
import ./Fields.bend as Y
import ./LebCall.bend as Call
import ./LebMachine.bend as H
import ./Octet.bend as Octet
import ./Leb.bend as D
import ./Semantics.bend as S
import ./Wasm.bend as W

def checked(+writer: W.Code, +ptr: Nat, +m: Nat, +x: Nat,
            proof: {W.run(writer,H.arguments(ptr,Nil{},B.low(64n,x)),m) ==
                    S.Good{S.Buffer{Nil{},D.encode(10n,B.low(64n,x))}} : S.Value}) ->
  Y.Obligation(Y.Unsigned{x},writer,ptr,m):
  proof

def all(fs: List<&2,Y.Field>, +ptr: Nat, +m: Nat) -> Y.Calls(fs,Call.code(),ptr,m):
  match fs:
    case Nil{}:
      Unit{}
    case Y.Byte{x} <> rest:
      (Unit{},all(rest,ptr,m))
    case Y.Raw{data} <> rest:
      (Unit{},all(rest,ptr,m))
    case Y.Unsigned{+x} <> rest:
      (checked(Call.code(),ptr,m,x,Call.correct(Nil{},x,ptr,m)),all(rest,ptr,m))
