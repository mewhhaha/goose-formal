import Base
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U
import ./SizeGuarded.bend as G
import ./ScheduleOrder.bend as O
import ./SizeFresh.bend as V
import ./ClassInvariant.bend as H
import ./ClassQuery.bend as Q
import ./ClassFields.bend as P
import ./LayoutSchedule.bend as Sch

# Each query restarts from a subplan of the full schedule. The field
# loop distributes that bound to children, even after a nested write.
def induction(+s: S.Schedule, +query: Bool, +xs: List<&2,List<&2,Nat>>,
              +valid: {Sch.valid(s,query) == True{} : Bool}) -> H.Goal(query,s,xs):
  match s query:
    case S.NoChild{} True{}:
      +ys => +at => +a => sound => budget => fit => ok => Unit{}
    case S.Exhausted{} False{}:
      +ys => +at => +a => sound => budget => fit => ok => Unit{}
    case S.Query{+fields} True{}:
      +ys => +at => +a => sound => budget => fit => ok =>
        Q.enter(fields,xs,induction(fields,False{},xs,valid),ys,at,a,sound,budget,fit,ok)
    case S.Visit{+sub,+rest} False{}:
      +l = Sch.valid(sub,True{})
      +r = Sch.valid(rest,False{})
      +ys => +at => +a => sound => budget => fit => ok =>
        P.visit(sub,rest,xs,ys,at,a,induction(sub,True{},xs,U.left(l,r,valid)),
          induction(rest,False{},xs,U.right(l,r,valid)),sound,budget,ok)
    case S.NoChild{} False{}:
      Sch.absurd(H.Goal(False{},S.NoChild{},xs),Sch.impossible(valid))
    case S.Exhausted{} True{}:
      Sch.absurd(H.Goal(True{},S.Exhausted{},xs),Sch.impossible(valid))
    case S.Query{fields} False{}:
      Sch.absurd(H.Goal(False{},S.Query{fields},xs),Sch.impossible(valid))
    case S.Visit{sub,rest} True{}:
      Sch.absurd(H.Goal(True{},S.Visit{sub,rest},xs),Sch.impossible(valid))

def call(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> D.Reply:
  U.answer(G.root(xs,ys),xs,ys,D.At{i},D.Class0{})

def sound(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          ok: {A.allowed(xs,ys,i) == True{} : Bool}, valid: H.Valid(xs,ys)) ->
  H.Correct(xs,V.fresh(xs,ys,i),call(xs,ys,i)):
  +s = G.root(xs,ys)
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  induction(s,True{},xs,Sch.schedule(depth,links))(ys,D.At{i},D.Class0{},valid,
    O.full(depth,links),O.refl(s),ok)
