import Base
import ./Event.bend as E
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as Model
import ./Capture.bend as C
import ./Requires.bend as Requires

law record_event:
  for +events: List<&2,List<&2,Nat>>
  for +enabled: Bool
  for +code: List<&2,Nat>
  for +op: Nat
  for +arg: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(events,enabled,code,op,arg),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,enabled,code,op,arg) == S.Good{E.recorded(events,enabled,code,op,arg)} : S.Value}
