import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Event.bend as E
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

def following(serial: Nat) -> Nat:
  S.sum(64n,serial,1n)

# The opening instruction with its block type, its event, and a new label
# with the next serial number. The opcode and the type are single bytes.
def begun(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +result: Nat) -> S.Atom:
  S.Pair{S.Word{following(serial)},
    S.Field{0n,E.recorded(events,on,code,S.bits64(op),0n),S.Field{1n,S.Bit{on},
      S.Field{2n,S.Buffer{S.concat(S.concat(code,[B.low(8n,S.bits64(op))]),[B.low(8n,S.bits64(result))]),Nil{}},
        S.Field{6n,S.Table{S.extend_rows(labels,[following(serial)])},S.Field{26n,S.Word{following(serial)},S.EmptyRecord{}}}}}}}

law begin:
  for +events: List<&2,List<&2,Nat>>
  for +on: Bool
  for +code: List<&2,Nat>
  for +labels: List<&2,List<&2,Nat>>
  for +serial: Nat
  for +op: Nat
  for +result: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(events,on,code,labels,serial,op,result),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,on,code,labels,serial,op,result) == S.Good{begun(events,on,code,labels,serial,op,result)} : S.Value}
