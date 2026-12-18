import Base
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./Target.bend as T
import ./ImageFrame.bend as H
import ./ImageStep.bend as E
import ./ImageQuery.bend as U
import ./Bounds.bend as B
import ./ImageSource.bend as Q
import ./Goose.bend as G
import ./Capture.bend as K

# A query schedule has one visit for the array child, then a linked
# field scan. Both kinds of child start a new query schedule.
def valid(s: S.Schedule,query: Bool) -> Bool:
  match s query:
    case S.NoChild{} True{}: True{}
    case S.Exhausted{} False{}: True{}
    case S.Query{S.Visit{sub,tail}} True{}: Bool.and(valid(sub,True{}),valid(tail,False{}))
    case S.Visit{sub,tail} False{}: Bool.and(valid(sub,True{}),valid(tail,False{}))
    case _ _: False{}

def passes(n: Nat,+child: S.Schedule,+ok: {valid(child,True{}) == True{} : Bool}) ->
  {valid(S.passes(n,child),False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++n:
      %Equal.sym(Bool,valid(child,True{}),True{},ok) :
        {Bool.and(_,valid(S.passes(n,child),False{})) == True{} : Bool}
      passes(n,child,ok)

def plan(depth: Nat,+links: Nat) ->
  {valid(S.schedule(depth,1n+links),True{}) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++n: passes(1n+links,S.schedule(n,1n+links),plan(n,links))

def absurd(-A: Type,bad: Empty) -> A:
  match bad:

def impossible(-A: Type,bad: {False{} == True{} : Bool}) -> A:
  absurd(A,(%Equal.sym(Bool,False{},True{},bad) : B.Truth(_) Unit{}))

def left(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: impossible({False{} == True{} : Bool},ok)

def right(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: impossible({b == True{} : Bool},ok)

def empty(+ls: W.Locals,+j: R.Cursor,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {H.done(W.exec(W.exhausted(),H.at(ls,j),m),m) == H.end(D.run(S.Exhausted{},xs,ys,j)) : W.Flow}:
  match j:
    case R.At{_}: {==}
    case R.NoFields{}: {==}
    case R.Outside{}: {==}

def Goal(query: Bool,s: S.Schedule,a: H.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,m: Nat) -> Type:
  match query:
    case True{}: H.Query(s,a,xs,ys,m)
    case False{}: H.Loop(s,a,xs,ys,m)

def induction(+s: S.Schedule,+query: Bool,+a: H.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +m: Nat,+ok: {valid(s,query) == True{} : Bool}) -> Goal(query,s,a,xs,ys,m):
  match s query:
    case S.NoChild{} True{}:
      +i => +top => +base => {==}
    case S.Exhausted{} False{}:
      +ls => +j => receiver => saved => empty(ls,j,m,xs,ys)
    case S.Query{S.Visit{+sub,+rest}} True{}:
      +x = valid(sub,True{})
      +y = valid(rest,False{})
      U.simulate(a,xs,ys,m,sub,rest,induction(sub,True{},a,xs,ys,m,left(x,y,ok)),
        induction(rest,False{},a,xs,ys,m,right(x,y,ok)))
    case S.Visit{+sub,+rest} False{}:
      +x = valid(sub,True{})
      +y = valid(rest,False{})
      +ls => +j => receiver => saved =>
        E.simulate(a,xs,ys,m,sub,rest,induction(sub,True{},a,xs,ys,m,left(x,y,ok)),
          induction(rest,False{},a,xs,ys,m,right(x,y,ok)),ls,j,receiver,saved)
    case S.Exhausted{} True{}: impossible(Goal(True{},S.Exhausted{},a,xs,ys,m),ok)
    case S.NoChild{} False{}: impossible(Goal(False{},S.NoChild{},a,xs,ys,m),ok)
    case S.Query{S.NoChild{}} True{}: impossible(Goal(True{},S.Query{S.NoChild{}},a,xs,ys,m),ok)
    case S.Query{S.Exhausted{}} True{}: impossible(Goal(True{},S.Query{S.Exhausted{}},a,xs,ys,m),ok)
    case S.Query{S.Query{t}} True{}: impossible(Goal(True{},S.Query{S.Query{t}},a,xs,ys,m),ok)
    case S.Query{S.Visit{h,t}} False{}: impossible(Goal(False{},S.Query{S.Visit{h,t}},a,xs,ys,m),ok)
    case S.Query{S.NoChild{}} False{}: impossible(Goal(False{},S.Query{S.NoChild{}},a,xs,ys,m),ok)
    case S.Query{S.Exhausted{}} False{}: impossible(Goal(False{},S.Query{S.Exhausted{}},a,xs,ys,m),ok)
    case S.Query{S.Query{t}} False{}: impossible(Goal(False{},S.Query{S.Query{t}},a,xs,ys,m),ok)
    case S.Visit{h,t} True{}: impossible(Goal(True{},S.Visit{h,t},a,xs,ys,m),ok)

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat,+links: Nat) ->
  {W.observe(W.exec(C.linked(depth,links),H.start(T.inputs(xs,ys,i,r,d,h,e,g)),m)) ==
   D.value(D.run(S.schedule(depth,1n+links),xs,ys,R.At{i})) : S.Value}:
  +s = S.schedule(depth,1n+links)
  +a : H.ABI = H.Header{r,d,h,e,g}
  +entry = H.start(T.inputs(xs,ys,i,r,d,h,e,g))
  +v = D.run(s,xs,ys,R.At{i})
  %C.schedule(depth,links) : {W.observe(W.exec(_,entry,m)) == D.value(v) : S.Value}
  H.publish(W.exec(C.code(s),entry,m),v,induction(s,True{},a,xs,ys,m,plan(depth,links))(i,True{},W.BaseLocals{}))

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.search(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,xs) ==
   G.eval(K.tree(),K.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +out = D.value(D.result(xs,ys,i))
  +target = G.eval(K.tree(),K.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.search(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),ys,xs),
    out,target,linked(xs,ys,i,r,d,h,e,g,m,1n+S.rows(ys),1n+S.rows(xs)),
    Equal.sym(S.Value,target,out,Q.source(S.Modulo{m},xs,ys,i)))
