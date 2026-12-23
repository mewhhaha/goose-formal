import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./EventInstruction.bend as I
import ./Emission.bend as N
import ./Goose.bend as G
import ./Model.bend as Model
import ./Parts.bend as P
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./SignedAddress.bend as A

# The code before the final local.set.
def summed(+code: List<&2,Nat>, +cursor: Nat, +amount: Nat, +wide: Bool) -> List<&2,Nat>:
  +read = S.concat(code,N.instruction(32n,cursor))
  +number = S.concat(read,A.bytes(amount,wide))
  S.concat(number,[A.opcode(wide)])

# local.get cursor, the constant, the address addition and local.set
# cursor, in this order. The second event records the later offset.
def advanced(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat,
             +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Atom:
  +before = summed(code,cursor,amount,wide)
  +rows = N.logged(events,on,params,code,32n,cursor)
  N.record(N.logged(rows,on,params,before,33n,cursor),on,S.concat(before,N.instruction(33n,cursor)),params)

# The record keeps its flags and parameter count. Its code grows by the
# four instructions, and each access adds the event the writer defines.
law advance:
  for +events: List<&2,List<&2,Nat>>
  for +on: Bool
  for +code: List<&2,Nat>
  for +params: Nat
  for +cursor: Nat
  for +amount: Nat
  for +wide: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,on,code,params,cursor,amount,wide) ==
   S.Good{advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}
