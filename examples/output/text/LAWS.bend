import Base
import ./Semantics.bend as S
import ./Model.bend as M

# All help text goes to stdout in at least one nonempty write.
# The separate execution theorem retains the ordered bytes of every call.
def text(trace: S.Atom) -> Bool:
  match trace:
    case S.Bit{True{}}: True{}
    case S.Pair{S.Pair{S.Bit{False{}},S.View{0n,1n+n,data}},t}: text(t)
    case _: False{}

def section(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Pair{event,tail}}: text(S.Pair{event,tail})
    case _: False{}

law stdout:
  {section(M.run()) == True{} : Bool}
