import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeConnect.bend as N
import ./SizeCursor.bend as U
import ./SizeProbe.bend as K
import ./SizeLoop.bend as O
import ./SizePlan.bend as P
import ./SizeTurn.bend as Y
import ./SizeSource.bend as Q
import ./Target.bend as T
import ./Goose.bend as G
import ./Capture.bend as A

def exhausted(+f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(O.loop(W.exhausted()),f,m)

def failed(+f: W.Flow,+m: Nat,+ys: List<&2,List<&2,Nat>>,
           ok: {f == R.start(L.frame(f),ys) : W.Flow}) ->
  {L.look(exhausted(f,m)) == L.SizeStop{} : L.View}:
  %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),ok) :
    {L.look(exhausted(_,m)) == L.SizeStop{} : L.View}
  {==}

def stop(+f: W.Flow,+m: Nat,p: W.Slot,i: Nat,+ys: List<&2,List<&2,Nat>>,j: D.Cursor,c: D.Class,
         ok: U.Holds(U.goal(p,W.Long{i},ys,j,c),f)) ->
  {L.look(exhausted(f,m)) == L.SizeStop{} : L.View}:
  match j:
    case D.Outside{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {L.look(exhausted(_,m)) == L.SizeStop{} : L.View}
      {==}
    case D.At{n}:
      (same,r,k,j,x) = ok
      failed(f,m,ys,same)
    case D.NoFields{}:
      (same,r,k,j,x) = ok
      failed(f,m,ys,same)

def Goal(query: Bool,s: S.Schedule,a: R.ABI,xs: List<&2,List<&2,Nat>>,m: Nat) -> Type:
  match query:
    case True{}: N.Query(s,a,xs,m)
    case False{}: O.Loop(s,a,xs,m)

# There is one decreasing schedule for both languages. Child calls and
# the tail of the field chain have independent induction hypotheses.
def induction(+s: S.Schedule,+query: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
              +valid: {P.valid(s,query) == True{} : Bool}) -> Goal(query,s,a,xs,m):
  match s query:
    case S.NoChild{} True{}:
      +ys => +i => +top => +ls => length => {==}
    case S.Exhausted{} False{}:
      +ys => +i => +j => +c => +f => ok => length =>
        +p = R.owner(a,xs)
        +op = O.loop(W.exhausted())
        L.use(exhausted(f,m),exhausted(F.path(f),m),L.SizeStop{},F.through(op,f,m),
          stop(F.path(f),m,p,i,ys,j,c,U.evidence(f,U.goal(p,W.Long{i},ys,j,c),ok)))
    case S.Query{+fields} True{}:
      N.simulate(fields,a,xs,m,O.connect(fields,a,xs,m,induction(fields,False{},a,xs,m,valid)))
    case S.Visit{+sub,+rest} False{}:
      +u = P.valid(sub,True{})
      +v = P.valid(rest,False{})
      Y.simulate(sub,rest,a,xs,m,induction(sub,True{},a,xs,m,Q.head(u,v,P.both(u,v,valid))),
        induction(rest,False{},a,xs,m,Q.tail(u,v,P.both(u,v,valid))))
    case S.NoChild{} False{}:
      P.absurd(Goal(False{},S.NoChild{},a,xs,m),P.impossible(valid))
    case S.Exhausted{} True{}:
      P.absurd(Goal(True{},S.Exhausted{},a,xs,m),P.impossible(valid))
    case S.Query{fields} False{}:
      P.absurd(Goal(False{},S.Query{fields},a,xs,m),P.impossible(valid))
    case S.Visit{sub,rest} True{}:
      P.absurd(Goal(True{},S.Visit{sub,rest},a,xs,m),P.impossible(valid))

# Delay specialization to the actual row counts until the rewritten
# schedule has been matched against the complete recursive program.
def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat,+links: Nat) ->
  {W.revision_result(W.exec(C.linked(depth,links),R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys),m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    D.value(xs,D.run(S.schedule(depth,links),S.Modulo{m},xs,ys,D.At{S.bits64(i)},D.Class0{})) : S.Value}:
  +s = S.schedule(depth,links)
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  +entry = R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys)
  +v = D.run(s,S.Modulo{m},xs,ys,D.At{S.bits64(i)},D.Class0{})
  %C.schedule(depth,links) :
    {W.revision_result(W.exec(_,entry,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     D.value(xs,v) : S.Value}
  R.publish(W.exec(C.code(s),entry,m),v,xs,ys,
    induction(s,True{},a,xs,m,P.schedule(depth,links))(ys,S.bits64(i),True{},W.BaseLocals{},{==}))

# Keep the raw entry expression in the theorem. Converting two differently
# packaged calls otherwise makes the kernel unfold the optimized function.
def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +out = D.result(S.Modulo{m},xs,ys,S.bits64(i))
  +target = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.recursive(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    out,target,linked(xs,ys,i,r,d,h,e,g,m,1n+S.rows(ys),1n+S.rows(xs)),
    Equal.sym(S.Value,target,out,Q.source(S.Modulo{m},xs,ys,i)))
