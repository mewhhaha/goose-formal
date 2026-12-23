import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./EventInstruction.bend as I
import ./Goose.bend as G
import ./Model.bend as Model
import ./Parts.bend as P
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./SignedAddress.bend as A

def instruction(+tag: Nat, +slot: Nat) -> List<&2,Nat>:
  B.low(8n,tag) <> P.unsigned(slot)

# An access to a parameter, or with recording off, leaves the table alone.
def logged(+events: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat, +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Bool.and(I.access(params,slot),on),
    S.extend_rows(events,[B.low(32n,S.count(code)),B.low(32n,slot),B.low(8n,tag)]),events)

# The code before the final local.set.
def summed(+code: List<&2,Nat>, +cursor: Nat, +amount: Nat, +wide: Bool) -> List<&2,Nat>:
  +read = S.concat(code,instruction(32n,cursor))
  +number = S.concat(read,A.bytes(amount,wide))
  S.concat(number,[A.opcode(wide)])

def record(events: List<&2,List<&2,Nat>>, on: Bool, code: List<&2,Nat>, params: Nat) -> S.Atom:
  S.Field{0n,S.Table{events},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{code,Nil{}},S.Field{25n,S.Word{params},S.EmptyRecord{}}}}}

# local.get cursor, the constant, the address addition and local.set
# cursor, in this order. The second event records the later offset.
def advanced(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat,
             +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Atom:
  +before = summed(code,cursor,amount,wide)
  +rows = logged(events,on,params,code,32n,cursor)
  record(logged(rows,on,params,before,33n,cursor),on,S.concat(before,instruction(33n,cursor)),params)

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
