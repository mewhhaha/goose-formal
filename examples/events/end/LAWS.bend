import Base
import ./Capture.bend as C
import ./Event.bend as E
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

def without_last(labels: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  match labels:
    case Nil{}: Nil{}
    case head <> tail: S.front(tail,head)

# The end instruction, its event, and the enclosing label is closed.
def ended(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{0n,E.recorded(events,on,code,11n,0n),S.Field{1n,S.Bit{on},
    S.Field{2n,S.Buffer{S.concat(code,[11n]),Nil{}},S.Field{6n,S.Table{without_last(labels)},S.EmptyRecord{}}}}}

law end:
  for +events: List<&2,List<&2,Nat>>
  for +on: Bool
  for +code: List<&2,Nat>
  for +labels: List<&2,List<&2,Nat>>
  for ok: {G.eval(Requires.entry(),C.inputs(events,on,code,labels),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,on,code,labels) == S.Good{ended(events,on,code,labels)} : S.Value}
