import Base
import ./EventAllocation.bend as A
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as Model
import ./Capture.bend as C
import ./Requires.bend as Requires

def opcode() -> Nat:
  33n

law emit_allocate:
  for +events: List<&2,List<&2,Nat>>
  for +enabled: Bool
  for +code: List<&2,Nat>
  for +locals: List<&2,List<&2,Nat>>
  for +params: Nat
  for +ty: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(events,enabled,code,locals,params,ty),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,enabled,code,locals,params,ty) ==
   S.Good{A.effect(events,enabled,code,locals,ty,opcode(),A.slot(params,locals))} : S.Value}
