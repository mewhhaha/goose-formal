import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as Model
import ./Capture.bend as C
import ./Requires.bend as Requires

# Event fields follow the WbEvent declaration. The offset is measured
# before the instruction is emitted, even for a nonempty code buffer.
def recorded(+events: List<&2,List<&2,Nat>>, enabled: Bool, code: List<&2,Nat>, op: Nat, arg: Nat) -> S.Atom:
  row : List<&2,Nat> = [B.low(32n,S.count(code)),B.low(32n,arg),B.low(8n,op)]
  S.Table{Bool.pick(List<&2,List<&2,Nat>>,enabled,S.extend_rows(events,row),events)}

law record_event:
  for +events: List<&2,List<&2,Nat>>
  for +enabled: Bool
  for +code: List<&2,Nat>
  for +op: Nat
  for +arg: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(events,enabled,code,op,arg),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,enabled,code,op,arg) == S.Good{recorded(events,enabled,code,op,arg)} : S.Value}
