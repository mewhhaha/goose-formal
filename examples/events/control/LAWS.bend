import Base
import ./Bits.bend as B
import ./Event.bend as E
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as Model
import ./Capture.bend as C
import ./Requires.bend as Requires

def effect(+events: List<&2,List<&2,Nat>>, enabled: Bool, +code: List<&2,Nat>, +op: Nat) -> S.Atom:
  S.Pair{E.recorded(events,enabled,code,op,0n),S.Buffer{code,[B.low(8n,op)]}}

law emit_control:
  for +events: List<&2,List<&2,Nat>>
  for +enabled: Bool
  for +code: List<&2,Nat>
  for +op: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(events,enabled,code,op),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,enabled,code,op) == S.Good{effect(events,enabled,code,op)} : S.Value}
