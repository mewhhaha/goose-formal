import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model

# "#define "
def define() -> List<&2,Nat>:
  [35n,100n,101n,102n,105n,110n,101n,32n]

# "value_"
def value() -> List<&2,Nat>:
  [118n,97n,108n,117n,101n,95n]

# "#define <prefix><id><params> <prefix>value_<id><args>" and a line break.
def line(+prefix: List<&2,Nat>, +id: List<&2,Nat>, +params: List<&2,Nat>, +args: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(define(),S.concat(prefix,S.concat(id,S.concat(params,S.concat([32n],S.concat(prefix,
    S.concat(value(),S.concat(id,S.concat(args,[10n])))))))))

law emit:
  for +xs: List<&2,Nat>
  for +prefix: List<&2,Nat>
  for +id: Nat
  for +params: List<&2,Nat>
  for +args: List<&2,Nat>
  {Model.run(xs,prefix,id,params,args) ==
   S.Good{S.Buffer{xs,line(prefix,S.signed_digits(B.low(64n,id)),params,args)}} : S.Value}
