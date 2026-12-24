import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

# GFixed g_fixed_
def declare() -> List<&2,Nat>: [71n,70n,105n,120n,101n,100n,32n,103n,95n,102n,105n,120n,101n,100n,95n]
# The release at the end of the scope and the begin of the pin.
def begins() -> List<&2,Nat>: [32n,95n,95n,97n,116n,116n,114n,105n,98n,117n,116n,101n,95n,95n,40n,40n,99n,108n,101n,97n,110n,117n,112n,40n,103n,95n,102n,105n,120n,101n,100n,95n,114n,101n,108n,101n,97n,115n,101n,41n,41n,41n,61n,103n,95n,102n,105n,120n,101n,100n,95n,98n,101n,103n,105n,110n,40n,115n,105n,122n,101n,111n,102n,40n]
# g_t
def type_name() -> List<&2,Nat>: [103n,95n,116n]
# ),
def comma() -> List<&2,Nat>: [41n,44n]
# 1 or 0
def flag(zero: Bool) -> List<&2,Nat>: Bool.pick(List<&2,Nat>,zero,[49n],[48n])
# ); and a new line with #define
def define() -> List<&2,Nat>: [41n,59n,10n,35n,100n,101n,102n,105n,110n,101n,32n]
# (*(
def open_cast() -> List<&2,Nat>: [32n,40n,42n,40n]
# *)
def close_cast() -> List<&2,Nat>: [42n,41n]
# g_fixed_
def pinned() -> List<&2,Nat>: [103n,95n,102n,105n,120n,101n,100n,95n]
# .data) and the end of the line
def data() -> List<&2,Nat>: [46n,100n,97n,116n,97n,41n,10n]

def then(a: List<&2,Nat>,b: List<&2,Nat>) -> List<&2,Nat>: S.concat(a,b)

# The variable is prefix and id, its type is g_t and the type's number.
def fixed(+prefix: List<&2,Nat>,+type_id: Nat,+id: Nat,zero: Bool) -> List<&2,Nat>:
  +number = S.signed_digits(id)
  +kind = S.signed_digits(type_id)
  then(declare(),then(prefix,then(number,then(begins(),then(type_name(),then(kind,then(comma(),then(flag(zero),
    then(define(),then(prefix,then(number,then(open_cast(),then(type_name(),then(kind,then(close_cast(),
      then(pinned(),then(prefix,then(number,data()))))))))))))))))))

# The declaration of a pinned value and the macro that reads it.
law emit:
  for +xs: List<&2,Nat>
  for +type_id: Nat
  for +prefix: List<&2,Nat>
  for +id: Nat
  for +zero: Bool
  {Model.run(xs,type_id,prefix,id,zero) ==
   S.Good{S.Buffer{xs,fixed(prefix,B.low(64n,type_id),B.low(64n,id),zero)}} : S.Value}
