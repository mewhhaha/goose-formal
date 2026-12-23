import Base
import ./Capture.bend as A
import ./ClonePlan.bend as J
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as P
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageAdvance.bend as V
import ./StorageCode.bend as C
import ./StorageDispatch.bend as M
import ./StorageExecution.bend as E
import ./StorageLoop.bend as U
import ./StorageProbe.bend as K
import ./StorageRule.bend as Q
import ./StorageSource.bend as Source
import ./Target.bend as T
import ./Wasm.bend as W

# An outer call and a nested call assign the two arguments in opposite
# orders. The table and its header keep the same length throughout.
def Query(+s: S.Schedule,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(C.code(s),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)) ==
    U.end(Q.run(s,S.Modulo{m},xs,ys,D.At{i})) : W.Flow}

def scan(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+m: Nat,+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         ih: U.Query(sub,a,xs,m),loops: U.Loops(S.Visit{sub,tail},a,xs,m)) -> E.Scan(sub,tail,a,xs,ys,i,m):
  +ls => +inside => owner => key =>
    M.execute(sub,tail,a,xs,ys,i,ls,m,ih,loops,owner,key,
      (%length : {Nat.is_lt(i,_) == True{} : Bool} inside),length)

def Goal(s: S.Schedule,q: Bool,top: Bool,a: R.ABI,xs: List<&2,List<&2,Nat>>,m: Nat) -> Type:
  match q:
    case True{}: Query(s,top,a,xs,m)
    case False{}: U.Loops(s,a,xs,m)

def induction(+s: S.Schedule,+q: Bool,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
              +valid: {J.valid(s,q) == True{} : Bool}) -> Goal(s,q,top,a,xs,m):
  match s q:
    case S.NoChild{} True{}: +ys => +i => +ls => length => {==}
    case S.Exhausted{} False{}: V.empty(a,xs,m)
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +x = J.valid(sub,True{})
      +y = J.valid(tail,False{})
      +ys => +i => +ls => length =>
        +size : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = length
        E.run(sub,tail,a,xs,ys,i,m,top,ls,
          scan(sub,tail,a,xs,ys,i,m,size,
            induction(sub,True{},False{},a,xs,m,P.head(x,y,P.both(x,y,valid))),
            induction(S.Visit{sub,tail},False{},False{},a,xs,m,valid)),size)
    case S.Visit{+sub,+tail} False{}:
      +x = J.valid(sub,True{})
      +y = J.valid(tail,False{})
      V.visit(sub,tail,a,xs,m,induction(sub,True{},False{},a,xs,m,P.head(x,y,P.both(x,y,valid))),
        induction(tail,False{},False{},a,xs,m,P.tail(x,y,P.both(x,y,valid))))
    case S.NoChild{} False{}: P.absurd(Goal(S.NoChild{},False{},top,a,xs,m),P.impossible(valid))
    case S.Exhausted{} True{}: P.absurd(Goal(S.Exhausted{},True{},top,a,xs,m),P.impossible(valid))
    case S.Visit{sub,tail} True{}: P.absurd(Goal(S.Visit{sub,tail},True{},top,a,xs,m),P.impossible(valid))
    case S.Query{S.Visit{sub,tail}} False{}:
      P.absurd(Goal(S.Query{S.Visit{sub,tail}},False{},top,a,xs,m),P.impossible(valid))
    case S.Query{S.NoChild{}} +b: P.absurd(Goal(S.Query{S.NoChild{}},b,top,a,xs,m),P.impossible(valid))
    case S.Query{S.Exhausted{}} +b: P.absurd(Goal(S.Query{S.Exhausted{}},b,top,a,xs,m),P.impossible(valid))
    case S.Query{S.Query{rest}} +b: P.absurd(Goal(S.Query{S.Query{rest}},b,top,a,xs,m),P.impossible(valid))

def outcome(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(U.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,rows}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == U.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),U.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat) ->
  {W.revision_result(W.exec(W.descend(depth,1n+S.rows(xs),T.recursion(),T.code()),
      R.start(T.inputs(xs,ys,i,r,l,h,e,g),ys),m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    X.value(xs,Q.run(S.schedule(depth,1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{i})) : S.Value}:
  +s = S.schedule(depth,1n+S.rows(xs))
  +a : R.ABI = R.Header{r,l,h,e,g,ys}
  +start = R.start(T.inputs(xs,ys,i,r,l,h,e,g),ys)
  +v = Q.run(s,S.Modulo{m},xs,ys,D.At{i})
  %C.descent(depth,S.rows(xs)) :
    {W.revision_result(W.exec(_,start,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     X.value(xs,v) : S.Value}
  publish(W.exec(C.code(s),start,m),v,xs,ys,
    induction(s,True{},True{},a,xs,m,J.schedule(depth,S.rows(xs)))(ys,i,W.BaseLocals{},{==}))

# Keep the two derivations separate when specializing the budget.
def coupled(+code: W.Code,+ls: W.Locals,+m: Nat,+target: W.Immediate,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+v: S.Value,+goal: S.Value,
            ok: {W.revision_result(W.exec(W.descend(1n+S.rows(ys),1n+S.rows(xs),target,code),
                  R.start(ls,ys),m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value},
            same: {goal == v : S.Value}) ->
  {W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == goal : S.Value}:
  Equal.trans(S.Value,W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    v,goal,ok,Equal.sym(S.Value,goal,v,same))

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  coupled(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),xs,ys,Q.result(S.Modulo{m},xs,ys,i),
    G.eval(A.tree(),A.inputs(xs,ys,i),S.Modulo{m}),
    linked(xs,ys,i,r,l,h,e,g,m,1n+S.rows(ys)),Source.source(S.Modulo{m},xs,ys,i))
