import Base
import ./FrameEnum.bend as E
import ./FrameHelper.bend as H
import ./FrameItems.bend as I
import ./FrameLinked.bend as B
import ./FrameMachine.bend as X
import ./FrameMeets.bend as M
import ./FrameOwn.bend as O
import ./FrameRows.bend as FR
import ./FrameRule.bend as Q
import ./FrameSearch.bend as SE
import ./FrameText.bend as C
import ./FrameTrade.bend as V
import ./FrameTurns.bend as T
import ./LayoutSchedule.bend as P
import ./RegionLoop.bend as RL
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Wasm.bend as W

# One schedule carries both functions: the search below, and the visits
# of its four loops. A search always has at least one visit to spare.
def fits(s: S.Schedule,query: Bool) -> Bool:
  match s query:
    case S.NoChild{} True{}: True{}
    case S.Exhausted{} False{}: True{}
    case S.Query{S.Visit{sub,rest}} True{}: Bool.and(fits(sub,True{}),fits(rest,False{}))
    case S.Visit{sub,rest} False{}: Bool.and(fits(sub,True{}),fits(rest,False{}))
    case _ _: False{}

def passes(n: Nat,+s: S.Schedule,+ok: {fits(s,True{}) == True{} : Bool}) -> {fits(S.passes(n,s),False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++n:
      %Equal.sym(Bool,fits(s,True{}),True{},ok) : {Bool.and(_,fits(S.passes(n,s),False{})) == True{} : Bool}
      passes(n,s,ok)

def schedule(depth: Nat,+n: Nat) -> {fits(S.schedule(depth,1n+n),True{}) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++d: passes(1n+n,S.schedule(d,1n+n),schedule(d,n))

def Search(+s: S.Schedule,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat) -> Type:
  T.Answers(B.build(k,s,B.Whole{}),a,xs,m,T.child(s,m,xs))

# The outermost call receives its arguments in the other order.
def Entry(+top: Bool,+s: S.Schedule,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat) -> Type:
  @+zs: U.Rows() -> @+j: Nat -> @+ls: W.Locals -> @+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals} -> @+length: K.Count(a,zs) ->
    {R.finish(W.limited(B.build(k,s,B.Whole{}),R.start(PP.params(top,R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) == RL.end(T.child(s,m,xs)(zs,j)) : W.Flow}

def Turns(+s: S.Schedule,g: Q.Group,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Type:
  match g:
    case Q.Owner{}: O.Walk(s,B.build(k,s,B.Turns{Q.Owner{}}),a,xs,i,m)
    case Q.Record{}: V.Walk(s,B.build(k,s,B.Turns{Q.Record{}}),a,xs,i,m)
    case Q.Items{}: I.Walk(s,B.build(k,s,B.Turns{Q.Items{}}),a,xs,i,m)
    case Q.Payloads{}: E.Walk(s,B.build(k,s,B.Turns{Q.Payloads{}}),k,a,xs,i,m)

# The row stays free in the search and is fixed in a loop.
type Point is Data:
  Every{top: Bool}
  Loop{group: Q.Group,key: Nat}

def Goal(+s: S.Schedule,o: Point,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat) -> Type:
  match o:
    case Every{+top}: Entry(top,s,k,a,xs,m)
    case Loop{g,i}: Turns(s,g,k,a,xs,i,m)

def query(o: Point) -> Bool:
  match o:
    case Every{_}: True{}
    case Loop{_,_}: False{}

def counts(+s: S.Schedule,+a: R.ABI,+xs: U.Rows(),+m: Nat) -> T.Counts(a,T.child(s,m,xs)):
  +zs => +j => +length =>
    (%length : M.Held(_,T.child(s,m,xs)(zs,j)) E.held(S.rows(zs),T.child(s,m,xs)(zs,j),FR.frame(s,K.mode(m),Q.Owner{},xs,zs,D.At{j},0n)))

# The helper keeps the number of rows because the search does.
def sizes(+s: S.Schedule,+a: R.ABI,+xs: U.Rows(),+m: Nat) -> T.Counts(a,O.answer(s,m,xs)):
  +zs => +j => +length =>
    +c = T.child(s,m,xs)(zs,j)
    (%length : M.Held(_,O.answer(s,m,xs)(zs,j))
      E.held(S.rows(zs),O.answer(s,m,xs)(zs,j),FR.component(S.rows(zs),D.nonnegative(j),Nat.is_lt(j,S.rows(zs)),Q.encoded(S.row_at(zs,j)),zs,c,{==},
        FR.frame(s,K.mode(m),Q.Owner{},xs,zs,D.At{j},0n))))

def nothing(+top: Bool,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat) -> Entry(top,S.NoChild{},k,a,xs,m):
  +zs => +j => +ls => +bare => +length => {==}

def stopped(+g: Q.Group,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Turns(S.Exhausted{},g,k,a,xs,i,m):
  match g:
    case Q.Owner{}: O.stop(a,xs,i,m)
    case Q.Record{}: V.stop(a,xs,i,m)
    case Q.Items{}: I.stop(a,xs,i,m)
    case Q.Payloads{}: E.stop(k,a,xs,i,m)

def visited(+g: Q.Group,+sub: S.Schedule,+rest: S.Schedule,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat,+same: E.Linked(a,xs,k),
            reply: Search(sub,k,a,xs,m),go: Turns(rest,g,k,a,xs,i,m),pass: Turns(rest,g,k,a,xs,i,m)) -> Turns(S.Visit{sub,rest},g,k,a,xs,i,m):
  match g:
    case Q.Owner{}:
      +child = B.build(k,sub,B.Whole{})
      +next = B.build(k,rest,B.Turns{g})
      O.visit(sub,rest,C.helper(child),next,a,xs,i,m,sizes(sub,a,xs,m),H.answers(child,a,xs,m,sub,counts(sub,a,xs,m),reply),go,pass)
    case Q.Record{}:
      +child = B.build(k,sub,B.Whole{})
      +next = B.build(k,rest,B.Turns{g})
      V.visit(sub,rest,child,next,a,xs,i,m,counts(sub,a,xs,m),reply,go,pass)
    case Q.Items{}:
      +child = B.build(k,sub,B.Whole{})
      +next = B.build(k,rest,B.Turns{g})
      I.visit(sub,rest,child,next,a,xs,i,m,counts(sub,a,xs,m),reply,go,pass)
    case Q.Payloads{}:
      +child = B.build(k,sub,B.Whole{})
      +next = B.build(k,rest,B.Turns{g})
      E.visit(sub,rest,child,next,k,a,xs,i,m,same,counts(sub,a,xs,m),reply,go)

def searched(+sub: S.Schedule,+rest: S.Schedule,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat,+same: E.Linked(a,xs,k),reply: Search(sub,k,a,xs,m),
             owners: @+i: Nat -> Turns(S.Visit{sub,rest},Q.Owner{},k,a,xs,i,m),records: @+i: Nat -> Turns(S.Visit{sub,rest},Q.Record{},k,a,xs,i,m),
             items: @+i: Nat -> Turns(S.Visit{sub,rest},Q.Items{},k,a,xs,i,m),variants: @+i: Nat -> Turns(S.Visit{sub,rest},Q.Payloads{},k,a,xs,i,m)) ->
  X.Below(sub,rest,k,B.build(k,sub,B.Whole{}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Owner{}}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Record{}}),
    B.build(k,S.Visit{sub,rest},B.Turns{Q.Items{}}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Payloads{}}),a,xs,m):
  +ys => +i => +ls => +length => +ok => +here => +sign =>
    SE.search(sub,rest,k,B.build(k,sub,B.Whole{}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Owner{}}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Record{}}),
      B.build(k,S.Visit{sub,rest},B.Turns{Q.Items{}}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Payloads{}}),a,xs,ys,i,ls,m,same,length,ok,here,sign,
      counts(sub,a,xs,m),reply,owners(i),records(i),items(i),variants(i))

def induction(+s: S.Schedule,+o: Point,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat,+same: E.Linked(a,xs,k),+ok: {fits(s,query(o)) == True{} : Bool}) -> Goal(s,o,k,a,xs,m):
  match s o:
    case S.NoChild{} Every{+top}: nothing(top,k,a,xs,m)
    case S.Exhausted{} Loop{+g,+i}: stopped(g,k,a,xs,i,m)
    case S.Query{S.Visit{+sub,+rest}} Every{+top}:
      +u = fits(sub,True{})
      +v = fits(rest,False{})
      +left : {u == True{} : Bool} = P.head(u,v,P.both(u,v,ok))
      +right : {v == True{} : Bool} = P.tail(u,v,P.both(u,v,ok))
      +zs => +i => +ls => +bare => +length =>
        X.whole(top,sub,rest,k,B.build(k,sub,B.Whole{}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Owner{}}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Record{}}),
          B.build(k,S.Visit{sub,rest},B.Turns{Q.Items{}}),B.build(k,S.Visit{sub,rest},B.Turns{Q.Payloads{}}),a,xs,zs,i,ls,m,length,bare,
          searched(sub,rest,k,a,xs,m,same,induction(sub,Every{False{}},k,a,xs,m,same,left),
            +i => visited(Q.Owner{},sub,rest,k,a,xs,i,m,same,induction(sub,Every{False{}},k,a,xs,m,same,left),
              induction(rest,Loop{Q.Owner{},i},k,a,xs,m,same,right),induction(rest,Loop{Q.Owner{},i},k,a,xs,m,same,right)),
            +i => visited(Q.Record{},sub,rest,k,a,xs,i,m,same,induction(sub,Every{False{}},k,a,xs,m,same,left),
              induction(rest,Loop{Q.Record{},i},k,a,xs,m,same,right),induction(rest,Loop{Q.Record{},i},k,a,xs,m,same,right)),
            +i => visited(Q.Items{},sub,rest,k,a,xs,i,m,same,induction(sub,Every{False{}},k,a,xs,m,same,left),
              induction(rest,Loop{Q.Items{},i},k,a,xs,m,same,right),induction(rest,Loop{Q.Items{},i},k,a,xs,m,same,right)),
            +i => visited(Q.Payloads{},sub,rest,k,a,xs,i,m,same,induction(sub,Every{False{}},k,a,xs,m,same,left),
              induction(rest,Loop{Q.Payloads{},i},k,a,xs,m,same,right),induction(rest,Loop{Q.Payloads{},i},k,a,xs,m,same,right))))
    case S.Visit{+sub,+rest} Loop{+g,+i}:
      +u = fits(sub,True{})
      +v = fits(rest,False{})
      +right : {v == True{} : Bool} = P.tail(u,v,P.both(u,v,ok))
      visited(g,sub,rest,k,a,xs,i,m,same,induction(sub,Every{False{}},k,a,xs,m,same,P.head(u,v,P.both(u,v,ok))),
        induction(rest,Loop{g,i},k,a,xs,m,same,right),induction(rest,Loop{g,i},k,a,xs,m,same,right))
    case S.NoChild{} Loop{+g,+i}: P.absurd(Goal(S.NoChild{},Loop{g,i},k,a,xs,m),P.impossible(ok))
    case S.Exhausted{} Every{+top}: P.absurd(Goal(S.Exhausted{},Every{top},k,a,xs,m),P.impossible(ok))
    case S.Visit{+sub,+rest} Every{+top}: P.absurd(Goal(S.Visit{sub,rest},Every{top},k,a,xs,m),P.impossible(ok))
    case S.Query{+t} Loop{+g,+i}: P.absurd(Goal(S.Query{t},Loop{g,i},k,a,xs,m),P.impossible(ok))
    case S.Query{S.NoChild{}} Every{+top}: P.absurd(Goal(S.Query{S.NoChild{}},Every{top},k,a,xs,m),P.impossible(ok))
    case S.Query{S.Exhausted{}} Every{+top}: P.absurd(Goal(S.Query{S.Exhausted{}},Every{top},k,a,xs,m),P.impossible(ok))
    case S.Query{S.Query{+t}} Every{+top}: P.absurd(Goal(S.Query{S.Query{t}},Every{top},k,a,xs,m),P.impossible(ok))
