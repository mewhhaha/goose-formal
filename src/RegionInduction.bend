import Base
import ./LayoutSchedule.bend as P
import ./RegionExecution.bend as X
import ./RegionLoop.bend as U
import ./RegionTurn.bend as Y
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./Wasm.bend as W

def exhausted(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(U.loop(W.exhausted()),f,m)

# A truncated link chain traps in the emitted unreachable instruction
# even under the two labels surrounding each aggregate's loop.
def stop(+k: U.Scan,+f: W.Flow,+m: Nat,+p: W.Slot,+i: Nat,+j: Nat,+acc: Nat,+ys: List<&2,List<&2,Nat>>,
         ok: U.Holds(k,U.entry(k,p,i,j,acc,ys),f)) ->
  {L.look(exhausted(f,m)) == L.SizeStop{} : L.View}:
  (same,r,key,pos,x) = ok
  %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) :
    {L.look(exhausted(_,m)) == L.SizeStop{} : L.View}
  {==}

def empty(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> U.Loops(S.Exhausted{},a,xs,m):
  +k => +ys => +i => +j => +acc => +f => ok => length =>
    +p = R.owner(a,xs)
    +op = U.loop(W.exhausted())
    L.use(exhausted(f,m),exhausted(F.path(f),m),L.SizeStop{},F.through(op,f,m),
      stop(k,F.path(f),m,p,i,j,acc,ys,U.evidence(k,f,U.entry(k,p,i,j,acc,ys),ok)))

def no_child(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> U.Query(S.NoChild{},a,xs,m):
  +ys => +i => +top => +ls => length => {==}

def Goal(query: Bool,s: S.Schedule,a: R.ABI,xs: List<&2,List<&2,Nat>>,m: Nat) -> Type:
  match query:
    case True{}: U.Query(s,a,xs,m)
    case False{}: U.Loops(s,a,xs,m)

# Each visit makes a child query and then resumes its own field chain.
# The two recursive calls use separate parts of the same finite schedule.
def induction(+s: S.Schedule,+query: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
              +valid: {P.valid(s,query) == True{} : Bool}) -> Goal(query,s,a,xs,m):
  match s query:
    case S.NoChild{} True{}:
      no_child(a,xs,m)
    case S.Exhausted{} False{}:
      empty(a,xs,m)
    case S.Query{+fields} True{}:
      X.query(fields,a,xs,m,induction(fields,False{},a,xs,m,valid))
    case S.Visit{+sub,+rest} False{}:
      +u = P.valid(sub,True{})
      +v = P.valid(rest,False{})
      Y.visit(sub,rest,a,xs,m,induction(sub,True{},a,xs,m,P.head(u,v,P.both(u,v,valid))),
        induction(rest,False{},a,xs,m,P.tail(u,v,P.both(u,v,valid))))
    case S.NoChild{} False{}:
      P.absurd(Goal(False{},S.NoChild{},a,xs,m),P.impossible(valid))
    case S.Exhausted{} True{}:
      P.absurd(Goal(True{},S.Exhausted{},a,xs,m),P.impossible(valid))
    case S.Query{fields} False{}:
      P.absurd(Goal(False{},S.Query{fields},a,xs,m),P.impossible(valid))
    case S.Visit{sub,rest} True{}:
      P.absurd(Goal(True{},S.Visit{sub,rest},a,xs,m),P.impossible(valid))
