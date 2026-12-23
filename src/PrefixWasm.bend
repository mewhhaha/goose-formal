import Base
import ./Capture.bend as Source
import ./ClonePlan.bend as J
import ./Goose.bend as G
import ./ImageCode.bend as I
import ./ImageTypeCode.bend as Y
import ./ImageTypeExecution.bend as Image
import ./ImageTypePublish.bend as Reply
import ./ImageTypeRule.bend as X
import ./LayoutChildren.bend as Q
import ./LayoutSchedule.bend as O
import ./MemoFlagPublish.bend as Pub
import ./PrefixCode.bend as C
import ./PrefixLoop.bend as U
import ./PrefixQueryWasm.bend as K
import ./PrefixRule.bend as P
import ./PrefixSource.bend as Agree
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeCode.bend as B
import ./SizeProbe.bend as E
import ./SizeReturn.bend as R
import ./Target.bend as T
import ./Wasm.bend as W

# Both nested queries are linked at the table extents of the root call.
def spelled(+a: R.ABI,+xs: List<&2,List<&2,Nat>>) ->
  {Y.whole(B.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),I.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))) ==
    C.image(U.depth(a),U.links(xs)) : W.Code}:
  {==}

def Replies(+y: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(y,R.start(E.params(False{},R.owner(a,xs),i,ls),ys),m)) == Reply.end(X.run(S.Modulo{m},xs,ys,i)) : W.Flow}

def respell(+y: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,ok: Replies(y,a,xs,m)) -> U.Called(y,a,xs,m):
  +ys => +i => +ls => count => ok(ys,i,ls,count)

def images(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> U.Called(C.image(U.depth(a),U.links(xs)),a,xs,m):
  %spelled(a,xs) : U.Called(_,a,xs,m)
  respell(Y.whole(B.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),I.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))),a,xs,m,
    +ys => +i => +ls => count => Image.revised(a,xs,ys,i,m,False{},ls,count))

def sizes(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> K.Sizes(B.linked(U.depth(a),U.links(xs)),a,xs,m):
  +ys => +i => +ls => count =>
    +count : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = count
    +p : S.Policy = S.Modulo{m}
    +r = D.run(S.schedule(U.depth(a),U.links(xs)),p,xs,ys,D.At{i},D.Class0{})
    %U.sized(S.rows(R.initial(a)),xs,ys,i,m,count) :
      {F.path(Q.invoke(B.linked(U.depth(a),U.links(xs)),R.owner(a,xs),i,ys,ls,m)) == R.bind(R.end(_),ls) : W.Flow}
    Q.size(a,xs,ys,i,ls,m,U.depth(a),U.links(xs),count)

def Goal(+s: S.Schedule,q: Bool,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  match q:
    case True{}: U.Queried(U.code(s,a,xs),top,s,a,xs,m)
    case False{}: U.Walks(U.code(s,a,xs),s,a,xs,m)

def nested(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) ->
  {C.whole(B.linked(U.depth(a),U.links(xs)),U.code(S.Visit{sub,tail},a,xs)) == U.code(S.Query{S.Visit{sub,tail}},a,xs) : W.Code}:
  {==}

def query(+sub: S.Schedule,+tail: S.Schedule,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          walk: U.Walks(U.code(S.Visit{sub,tail},a,xs),S.Visit{sub,tail},a,xs,m)) ->
  U.Queried(U.code(S.Query{S.Visit{sub,tail}},a,xs),top,S.Query{S.Visit{sub,tail}},a,xs,m):
  %nested(sub,tail,a,xs) : U.Queried(_,top,S.Query{S.Visit{sub,tail}},a,xs,m)
  K.query(B.linked(U.depth(a),U.links(xs)),U.code(S.Visit{sub,tail},a,xs),sub,tail,top,a,xs,m,sizes(a,xs,m),walk)

def none(+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> U.Queried(W.exhausted(),top,S.NoChild{},a,xs,m):
  +ys => +i => +ls => count => {==}

def induction(+s: S.Schedule,+q: Bool,+top: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
              +valid: {J.valid(s,q) == True{} : Bool}) -> Goal(s,q,top,a,xs,m):
  match s q:
    case S.NoChild{} True{}: none(top,a,xs,m)
    case S.Exhausted{} False{}: U.empty(a,xs,m)
    case S.Query{S.Visit{+sub,+tail}} True{}:
      query(sub,tail,top,a,xs,m,induction(S.Visit{sub,tail},False{},False{},a,xs,m,valid))
    case S.Visit{+sub,+tail} False{}:
      +x = J.valid(sub,True{})
      +y = J.valid(tail,False{})
      U.visit(sub,tail,a,xs,m,images(a,xs,m),induction(sub,True{},False{},a,xs,m,O.head(x,y,O.both(x,y,valid))),
        induction(tail,False{},False{},a,xs,m,O.tail(x,y,O.both(x,y,valid))))
    case S.NoChild{} False{}: O.absurd(Goal(S.NoChild{},False{},top,a,xs,m),O.impossible(valid))
    case S.Exhausted{} True{}: O.absurd(Goal(S.Exhausted{},True{},top,a,xs,m),O.impossible(valid))
    case S.Visit{sub,tail} True{}: O.absurd(Goal(S.Visit{sub,tail},True{},top,a,xs,m),O.impossible(valid))
    case S.Query{S.Visit{sub,tail}} False{}:
      O.absurd(Goal(S.Query{S.Visit{sub,tail}},False{},top,a,xs,m),O.impossible(valid))
    case S.Query{S.NoChild{}} +b: O.absurd(Goal(S.Query{S.NoChild{}},b,top,a,xs,m),O.impossible(valid))
    case S.Query{S.Exhausted{}} +b: O.absurd(Goal(S.Query{S.Exhausted{}},b,top,a,xs,m),O.impossible(valid))
    case S.Query{S.Query{rest}} +b: O.absurd(Goal(S.Query{S.Query{rest}},b,top,a,xs,m),O.impossible(valid))

def outcome(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(Pub.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,rows}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),Pub.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

# The body with its backedges expanded, before the budgets are fixed.
def expanded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+start: W.Flow,+m: Nat,+depth: Nat,+v: S.Value,
             ok: {W.revision_result(W.exec(C.code(S.schedule(depth,1n+S.rows(xs)),1n+S.rows(ys),1n+S.rows(xs)),start,m),
                 5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value}) ->
  {W.revision_result(W.exec(W.descend(depth,1n+S.rows(xs),T.recursion(),
      W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs))),start,m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value}:
  %C.descent(depth,1n+S.rows(xs),1n+S.rows(ys),1n+S.rows(xs)) :
    {W.revision_result(W.exec(_,start,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value}
  ok

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,+depth: Nat) ->
  {W.revision_result(W.exec(W.descend(depth,1n+S.rows(xs),T.recursion(),
      W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs))),R.start(T.inputs(xs,ys,i,r,l,h,e,g),ys),m),
      5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) ==
    X.value(xs,P.run(S.schedule(depth,1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{S.bits64(i)})) : S.Value}:
  +s = S.schedule(depth,1n+S.rows(xs))
  +a : R.ABI = R.Header{r,l,h,e,g,ys}
  +start = R.start(T.inputs(xs,ys,i,r,l,h,e,g),ys)
  +v = P.run(s,S.Modulo{m},xs,ys,D.At{S.bits64(i)})
  expanded(xs,ys,start,m,depth,X.value(xs,v),
    publish(W.exec(U.code(s,a,xs),start,m),v,xs,ys,
      induction(s,True{},True{},a,xs,m,J.schedule(depth,S.rows(xs)))(ys,S.bits64(i),W.BaseLocals{},{==})))

# Keep the two derivations separate when the budgets are fixed.
def coupled(+code: W.Code,+ls: W.Locals,+m: Nat,+target: W.Immediate,
            +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+v: S.Value,+goal: S.Value,
            ok: {W.revision_result(W.exec(W.descend(1n+S.rows(ys),1n+S.rows(xs),target,code),
                  R.start(ls,ys),m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == v : S.Value},
            same: {goal == v : S.Value}) ->
  {W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == goal : S.Value}:
  Equal.trans(S.Value,W.recursive(code,ls,m,target,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    v,goal,ok,Equal.sym(S.Value,goal,v,same))

def named(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {P.result(p,xs,ys,i) == X.value(xs,P.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),p,xs,ys,D.At{i})) : S.Value}:
  {==}

def sourced(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) ->
  {G.eval(Source.tree(),Source.inputs(xs,ys,i),S.Modulo{m}) ==
    X.value(xs,P.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{S.bits64(i)})) : S.Value}:
  %named(S.Modulo{m},xs,ys,S.bits64(i)) : {G.eval(Source.tree(),Source.inputs(xs,ys,i),S.Modulo{m}) == _ : S.Value}
  Agree.source(S.Modulo{m},xs,ys,i)

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.recursive(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),T.inputs(xs,ys,i,r,l,h,e,g),m,
      T.recursion(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(Source.tree(),Source.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +code = W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs))
  coupled(code,T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),xs,ys,
    X.value(xs,P.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{S.bits64(i)})),
    G.eval(Source.tree(),Source.inputs(xs,ys,i),S.Modulo{m}),
    linked(xs,ys,i,r,l,h,e,g,m,1n+S.rows(ys)),sourced(xs,ys,i,m))
