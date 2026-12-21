import Base
import ./Capture.bend as A
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as V
import ./SizeClass.bend as H
import ./SizeReturn.bend as R
import ./ImageTypeRule.bend as X
import ./CloneCode.bend as C
import ./ClonePlan.bend as J
import ./LayoutSchedule.bend as P
import ./CloneRule.bend as Z
import ./CloneProbe.bend as K
import ./CloneLoop.bend as U
import ./CloneAdvance.bend as L
import ./CloneDispatch.bend as D
import ./CloneExecution.bend as E
import ./CloneSource.bend as Source
import ./Target.bend as T
import ./Wasm.bend as W

# The probe checked the old receiver. The dispatch sees the table
# returned by cc_image_type, whose length is the original header count.
def scan(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+m: Nat,
         +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         ih: U.Children(S.Visit{sub,tail},a,xs,m)) -> E.Scan(sub,tail,a,xs,ys,i,d,m):
  +inside => +outside => +zs => +ls => owner => key => depth => count =>
    +count : {S.rows(zs) == S.rows(R.initial(a)) : Nat} = count
    +original : {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} =
      %length : {Nat.is_lt(i,_) == True{} : Bool}
      inside
    +equal = Equal.trans(Nat,S.rows(ys),S.rows(R.initial(a)),S.rows(zs),length,
      Equal.sym(Nat,S.rows(zs),S.rows(R.initial(a)),count))
    D.execute(S.Visit{sub,tail},a,xs,zs,i,d,m,ls,ih,owner,key,depth,original,count,
      (%equal : {Bool.or(Cmp.is_lt(V.compare(i,0n)),Cmp.is_ge(V.compare(i,_))) == False{} : Bool}
        outside))

# Nested calls enter through the three-argument Wasm call frame. A new
# invocation starts with a fresh traversal budget, even on the same key.
def Query(+s: S.Schedule,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+d: Nat -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(U.code(s,1n,a,xs),R.start(K.params(top,R.owner(a,xs),i,d,ls),ys),m)) ==
    U.end(Z.run(s,S.Modulo{m},1n,xs,ys,H.At{i},d)) : W.Flow}

def Goal(s: S.Schedule,q: Bool,top: Bool,a: R.ABI,xs: List<&2,List<&2,Nat>>,m: Nat) -> Type:
  match q:
    case True{}: Query(s,top,a,xs,m)
    case False{}: U.Loops(s,a,xs,m)

def induction(+s: S.Schedule,+q: Bool,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
              +valid: {J.valid(s,q) == True{} : Bool}) -> Goal(s,q,top,a,xs,m):
  match s q:
    case S.NoChild{} True{}: +ys => +i => +d => +ls => length => {==}
    case S.Exhausted{} False{}: L.empty(a,xs,m)
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +x = J.valid(sub,True{})
      +y = J.valid(tail,False{})
      +ys => +i => +d => +ls => length =>
        +size : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = length
        E.run(sub,tail,a,xs,ys,i,d,m,top,ls,
          scan(sub,tail,a,xs,ys,i,d,m,size,
            (induction(sub,True{},False{},a,xs,m,P.head(x,y,P.both(x,y,valid))),
              induction(S.Visit{sub,tail},False{},False{},a,xs,m,valid))),size)
    case S.Visit{+sub,+tail} False{}:
      +x = J.valid(sub,True{})
      +y = J.valid(tail,False{})
      L.visit(sub,tail,a,xs,m,induction(sub,True{},False{},a,xs,m,P.head(x,y,P.both(x,y,valid))),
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
  {R.observe(U.end(r),5n,S.Good{H.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,rows}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == U.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{H.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{H.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),U.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
           +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat) ->
  {W.revision_result(W.exec(W.descend_as(depth,1n+S.rows(xs),T.recursion(),3n,
      W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs))),R.start(T.inputs(xs,ys,i,d,r,l,h,e,g),ys),m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    X.value(xs,Z.run(S.schedule(depth,1n+S.rows(xs)),S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},S.bits64(d))) : S.Value}:
  +s = S.schedule(depth,1n+S.rows(xs))
  +a : R.ABI = R.Header{r,l,h,e,g,ys}
  +start = R.start(T.inputs(xs,ys,i,d,r,l,h,e,g),ys)
  +v = Z.run(s,S.Modulo{m},1n,xs,ys,H.At{S.bits64(i)},S.bits64(d))
  %C.schedule(1n+S.rows(ys),S.rows(xs),depth) :
    {W.revision_result(W.exec(_,start,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
     X.value(xs,v) : S.Value}
  publish(W.exec(U.code(s,1n,a,xs),start,m),v,xs,ys,
    induction(s,True{},True{},a,xs,m,J.schedule(depth,S.rows(xs)))(
      ys,S.bits64(i),S.bits64(d),W.BaseLocals{},{==}))

# Keep the two derivations separate when specializing the budget.
def coupled(+code: W.Code,+ls: W.Locals,+m: Nat,+target: W.Immediate,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+v: S.Value,+goal: S.Value,
            ok: {W.revision_result(W.exec(W.descend_as(S.clone_budget(S.rows(ys)),1n+S.rows(xs),target,3n,code),
                  R.start(ls,ys),m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value},
            same: {goal == v : S.Value}) ->
  {W.depth_query(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == goal : S.Value}:
  Equal.trans(S.Value,W.depth_query(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    v,goal,ok,Equal.sym(S.Value,goal,v,same))

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
              +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.depth_query(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),T.inputs(xs,ys,i,d,r,l,h,e,g),m,
      T.recursion(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(A.tree(),A.inputs(xs,ys,i,d),S.Modulo{m}) : S.Value}:
  +code = W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs))
  +target = G.eval(A.tree(),A.inputs(xs,ys,i,d),S.Modulo{m})
  coupled(code,T.inputs(xs,ys,i,d,r,l,h,e,g),m,T.recursion(),xs,ys,Z.result(S.Modulo{m},xs,ys,S.bits64(i),S.bits64(d)),target,
    linked(xs,ys,i,d,r,l,h,e,g,m,S.clone_budget(S.rows(ys))),Source.source(S.Modulo{m},xs,ys,i,d))
