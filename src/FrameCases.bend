import Base
import ./Capture.bend as C
import ./FrameCache.bend as F
import ./FrameGraph.bend as E
import ./FrameOutcome.bend as O
import ./FramePlain.bend as P
import ./FrameRoot.bend as T
import ./FrameRule.bend as R
import ./FrameTotal.bend as A
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Contracts.bend as K
import ./RegionCache.bend as W
import ./RegionMagnitude.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeBounds.bend as SB
import ./SizeClass.bend as D
import ./StorageGraph.bend as H
import ./TailRule.bend as U
import ./Token.bend as N

def plan(+xs: U.Rows(),+ys: U.Rows()) -> S.Schedule:
  S.schedule(1n+S.rows(ys),1n+S.rows(xs))

def reply(check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> W.Reply:
  R.run(plan(xs,ys),check,R.Owner{},xs,ys,D.At{i},0n)

def fields(s: S.Schedule) -> S.Schedule:
  match s:
    case S.Query{t}: t
    case S.NoChild{}: S.NoChild{}
    case S.Exhausted{}: S.Exhausted{}
    case S.Visit{a,b}: S.Visit{a,b}

def miss(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> W.Reply:
  +s = plan(xs,ys)
  F.write(i,R.allow(U.Plain{S.Exact{}},SB.small(i),R.image(U.Plain{S.Exact{}},xs,i,R.imaged(U.Plain{S.Exact{}},xs,ys,i),
    P.next(S.schedule(S.rows(ys),1n+S.rows(xs)),U.Plain{S.Exact{}},xs),+h => +zs => +j => +a => R.run(fields(s),U.Plain{S.Exact{}},h,xs,zs,j,a))))

def outside(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,out: {X.outside(i,ys) == True{} : Bool}) ->
  {reply(U.Plain{S.Exact{}},xs,ys,i) == W.Width{0n,ys} : W.Reply}:
  +rest = Bool.pick(W.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
    Bool.pick(W.Reply,F.hit(ys,i),W.Width{F.cached(ys,i),ys},miss(xs,ys,i)),W.Failed{})
  %Equal.sym(Bool,X.outside(i,ys),True{},out) : {Bool.pick(W.Reply,_,W.Width{0n,ys},rest) == W.Width{0n,ys} : W.Reply}
  {==}

def cached(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+inside: {X.outside(i,ys) == False{} : Bool},
           narrow: {D.valid_key(S.Exact{},i) == True{} : Bool},hit: {F.hit(ys,i) == True{} : Bool}) ->
  {reply(U.Plain{S.Exact{}},xs,ys,i) == W.Width{F.cached(ys,i),ys} : W.Reply}:
  +live = Nat.is_lt(i,S.rows(ys))
  +fits = D.valid_key(S.Exact{},i)
  +goal : W.Reply = W.Width{F.cached(ys,i),ys}
  +next = miss(xs,ys,i)
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {Bool.pick(W.Reply,_,W.Width{0n,ys},Bool.pick(W.Reply,Bool.and(live,fits),Bool.pick(W.Reply,F.hit(ys,i),goal,next),W.Failed{})) == goal : W.Reply}
  %Equal.sym(Bool,live,True{},H.inside(i,ys,inside)) :
    {Bool.pick(W.Reply,Bool.and(_,fits),Bool.pick(W.Reply,F.hit(ys,i),goal,next),W.Failed{}) == goal : W.Reply}
  %Equal.sym(Bool,fits,True{},narrow) : {Bool.pick(W.Reply,_,Bool.pick(W.Reply,F.hit(ys,i),goal,next),W.Failed{}) == goal : W.Reply}
  %Equal.sym(Bool,F.hit(ys,i),True{},hit) : {Bool.pick(W.Reply,_,goal,next) == goal : W.Reply}
  {==}

# The condition as the entry check evaluates it.
def entered(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,ok: {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  +b = E.allowed(xs,ys,S.bits64(id))
  N.enabled(True{},b,N.yes(S.bit(b),ok))

# A checked call that answers is the plain call, and one that meets the
# entry condition always answers.
def agreed(+xs: U.Rows(),+ys: U.Rows(),+n: Nat,+a: W.Reply,+b: W.Reply,good: O.Outcome(xs,ys,n,a),le: P.Below(a,b)) -> {a == b : W.Reply}:
  match a:
    case W.Failed{}: Empty.absurd({W.Failed{} == b : W.Reply},good)
    case W.Width{w,zs}: Equal.sym(W.Reply,b,W.Width{w,zs},le)

def bound(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Nat:
  E.score(plan(xs,ys),xs,ys,i)

def allowed(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {E.allowed(xs,ys,i) == True{} : Bool}) ->
  {reply(U.Checked{},xs,ys,i) == reply(U.Plain{S.Exact{}},xs,ys,i) : W.Reply}:
  agreed(xs,ys,bound(xs,ys,i),reply(U.Checked{},xs,ys,i),reply(U.Plain{S.Exact{}},xs,ys,i),A.total(xs,ys,i,ok),P.run(plan(xs,ys),xs)(R.Owner{},ys,D.At{i},0n))

def joined(-checks: S.Value,-plain: S.Value,-a: S.Value,-b: S.Value,left: {checks == a : S.Value},same: {a == b : S.Value},
           right: {plain == b : S.Value}) -> {checks == plain : S.Value}:
  %Equal.sym(S.Value,plain,b,right) : {checks == _ : S.Value}
  %same : {checks == _ : S.Value}
  left

def result(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {E.allowed(xs,ys,i) == True{} : Bool}) ->
  {R.result(U.Checked{},xs,ys,i) == R.result(U.Plain{S.Exact{}},xs,ys,i) : S.Value}:
  Equal.cong(W.Reply,S.Value,r => W.value(xs,r),reply(U.Checked{},xs,ys,i),reply(U.Plain{S.Exact{}},xs,ys,i),allowed(xs,ys,i,ok))

def calls(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+ok: {E.allowed(xs,ys,S.bits64(id)) == True{} : Bool}) ->
  {G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +i = S.bits64(id)
  joined(G.eval(K.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}),G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}),
    R.result(U.Checked{},xs,ys,i),R.result(U.Plain{S.Exact{}},xs,ys,i),T.checked(xs,ys,id),result(xs,ys,i,ok),T.source(S.Exact{},xs,ys,id))

# The answer of an accepted call, and how large it can be.
def Output(+xs: U.Rows(),+n: Nat,+v: S.Value) -> Type:
  (&w:Nat -> (&zs:U.Rows() -> {v == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} & M.Fits(w,n)))

def observe(+xs: U.Rows(),+ys: U.Rows(),+n: Nat,+v: S.Value,+r: W.Reply,good: O.Outcome(xs,ys,n,r),same: {v == W.value(xs,r) : S.Value}) -> Output(xs,n,v):
  match r:
    case W.Failed{}: Empty.absurd(Output(xs,n,v),good)
    case W.Width{+w,+zs}:
      (_,fit,_,_) = good
      (w,zs,same,fit)

def total(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ok: {E.allowed(xs,ys,i) == True{} : Bool}) ->
  O.Outcome(xs,ys,bound(xs,ys,i),reply(U.Plain{S.Exact{}},xs,ys,i)):
  %allowed(xs,ys,i,ok) : O.Outcome(xs,ys,bound(xs,ys,i),_)
  A.total(xs,ys,i,ok)
