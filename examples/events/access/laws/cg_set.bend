import Base
import ./EventInstruction.bend as I
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as Model
import ./Capture.bend as C
import ./Requires.bend as Requires

def opcode() -> Nat:
  33n

law emit_access:
  for +events: List<&2,List<&2,Nat>>
  for +enabled: Bool
  for +code: List<&2,Nat>
  for +params: Nat
  for +slot: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(events,enabled,code,params,slot),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,enabled,code,params,slot) ==
   S.Good{I.effect(events,I.access(params,slot),enabled,code,opcode(),slot)} : S.Value}
