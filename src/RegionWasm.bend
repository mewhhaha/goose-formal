import Base
import ./Capture.bend as A
import ./Goose.bend as G
import ./LayoutSchedule.bend as P
import ./RegionCache.bend as E
import ./RegionCode.bend as C
import ./RegionExecution.bend as X
import ./RegionLoop.bend as U
import ./RegionRule.bend as D
import ./RegionSource.bend as Z
import ./RegionTurn.bend as Y
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as H
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./Target.bend as T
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

def outcome(+r: E.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(U.end(r),5n,S.Good{H.record(xs,ys)}) == E.value(xs,r) : S.Value}:
  match r:
    case E.Failed{}: {==}
    case E.Width{w,rows}: {==}

def publish(+f: W.Flow,+r: E.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == U.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{H.record(xs,ys)}) == E.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{H.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),E.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),U.end(r),ok) : {R.observe(_,5n,input) == E.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

# Outer recursion consumes a decreasing type budget. The embedded
# image, class and field queries retain the original two table bounds.
def root(+depth: Nat,+links: Nat,+d: Nat,+n: Nat) ->
  {C.code(S.schedule(depth,links),1n,C.image(d,n)) ==
   W.descend(depth,links,T.recursion(),W.embedded(T.code(),T.queries(),d,n)) : W.Code}:
  %Equal.sym(W.Code,W.embedded(T.code(),T.queries(),d,n),C.original(C.image(d,n)),C.embedded(d,n)) :
    {C.code(S.schedule(depth,links),1n,C.image(d,n)) == W.descend(depth,links,T.recursion(),_) : W.Code}
  C.descent(depth,links,C.image(d,n))

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat,+links: Nat,
           proof: U.Query(S.schedule(depth,links),R.Header{r,d,h,e,g,ys},xs,m)) ->
  {W.revision_result(W.exec(W.descend(depth,links,T.recursion(),
      W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs))),R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys),m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    E.value(xs,D.run(S.schedule(depth,links),S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n)) : S.Value}:
  +s = S.schedule(depth,links)
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  +entry = R.start(T.inputs(xs,ys,i,r,d,h,e,g),ys)
  +v = D.run(s,S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n)
  %root(depth,links,1n+S.rows(ys),1n+S.rows(xs)) :
    {W.revision_result(W.exec(_,entry,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     E.value(xs,v) : S.Value}
  publish(W.exec(U.code(s,1n,a,xs),entry,m),v,xs,ys,
    proof(ys,S.bits64(i),True{},W.BaseLocals{},{==}))

# Connect the entry state and the result before instantiating the code.
# Keeping the machine body abstract avoids reducing the recursive program
# when checking the two independent derivations.
def coupled(+code: W.Code,+ls: W.Locals,+m: Nat,+target: W.Immediate,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+v: S.Value,+goal: S.Value,
            ok: {W.revision_result(W.exec(W.descend(1n+S.rows(ys),1n+S.rows(xs),target,code),R.start(ls,ys),m),
                 5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value},
            same: {goal == v : S.Value}) ->
  {W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == goal : S.Value}:
  Equal.trans(S.Value,W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    v,goal,ok,Equal.sym(S.Value,goal,v,same))

def agree(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+v: S.Value,
          source: {v == D.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}) ->
  {v == E.value(xs,D.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n)) : S.Value}:
  source

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),T.inputs(xs,ys,i,r,d,h,e,g),m,
      T.recursion(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  +out = E.value(xs,D.run(S.schedule(depth,links),S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},0n))
  +target = G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m})
  coupled(W.embedded(T.code(),T.queries(),depth,links),T.inputs(xs,ys,i,r,d,h,e,g),m,T.recursion(),xs,ys,out,target,
    linked(xs,ys,i,r,d,h,e,g,m,depth,links,induction(S.schedule(depth,links),True{},a,xs,m,P.schedule(depth,links))),
    agree(xs,ys,i,m,target,Z.source(S.Modulo{m},xs,ys,i)))
