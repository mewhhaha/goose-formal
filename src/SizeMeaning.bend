import Base
import ./LayoutSchedule.bend as J
import ./SizePlan.bend as P
import ./SizeQuery.bend as A
import ./SizeVisit.bend as L
import ./Semantics.bend as S

def induction(+s: S.Schedule,+query: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
              +valid: {J.valid(s,query) == True{} : Bool}) -> P.Goal(query,s,p,xs):
  match s query:
    case S.NoChild{} True{}:
      +ys => +i => +env => {==}
    case S.Exhausted{} False{}:
      +ys => +at => +a => +env => r => i => v => {==}
    case S.Query{+fields} True{}:
      A.simulate(fields,p,xs,induction(fields,False{},p,xs,valid))
    case S.Visit{+sub,+rest} False{}:
      +a = J.valid(sub,True{})
      +b = J.valid(rest,False{})
      L.simulate(False{},P.template(),sub,rest,p,xs,induction(sub,True{},p,xs,J.head(a,b,J.both(a,b,valid))),
        induction(rest,False{},p,xs,J.tail(a,b,J.both(a,b,valid))))
    case S.NoChild{} False{}:
      J.absurd(P.Goal(False{},S.NoChild{},p,xs),J.impossible(valid))
    case S.Exhausted{} True{}:
      J.absurd(P.Goal(True{},S.Exhausted{},p,xs),J.impossible(valid))
    case S.Query{fields} False{}:
      J.absurd(P.Goal(False{},S.Query{fields},p,xs),J.impossible(valid))
    case S.Visit{sub,rest} True{}:
      J.absurd(P.Goal(True{},S.Visit{sub,rest},p,xs),J.impossible(valid))
