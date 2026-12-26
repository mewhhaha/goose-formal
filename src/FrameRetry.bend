import Base
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameGraph.bend as G
import ./FrameOutcome.bend as O
import ./FrameReadback.bend as A
import ./FrameRule.bend as R
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./RegionGraphFrame.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeTotal.bend as V
import ./TailRule.bend as U

# Only the number of rows is needed from the recursive calls. FrameTotal
# supplies that fact and rules out failure for an admitted query.
def Again(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Unit
    case C.Width{+n,+zs}: @size: {S.rows(zs) == S.rows(ys) : Nat} ->
      {E.reply(U.Plain{S.Exact{}},xs,zs,i) == C.Width{n,zs} : C.Reply}

def pick(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+b: Bool,+x: C.Reply,+y: C.Reply,
         yes: @on: {b == True{} : Bool} -> Again(xs,ys,i,x),
         no: @off: {b == False{} : Bool} -> Again(xs,ys,i,y)) -> Again(xs,ys,i,Bool.pick(C.Reply,b,x,y)):
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def inside(+ys: U.Rows(),+zs: U.Rows(),+i: Nat,ok: {X.outside(i,ys) == False{} : Bool},
           size: {S.rows(zs) == S.rows(ys) : Nat}) -> {X.outside(i,zs) == False{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),size) :
    {Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))) == False{} : Bool}
  ok

# A successful miss ends by publishing on the last child's table. The
# next lookup therefore reads the full answer without running any child.
def write(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: C.Reply,
          in: {X.outside(i,ys) == False{} : Bool},fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  Again(xs,ys,i,F.write(i,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+n,+zs}:
      +out = F.changed(zs,i,n)
      pick(xs,ys,i,Nat.is_lt(i,S.rows(zs)),C.Width{n,out},C.Failed{},
        +ok => size =>
          %A.exact(zs,i,n,ok) : {E.reply(U.Plain{S.Exact{}},xs,out,i) == C.Width{_,out} : C.Reply}
          E.cached(xs,out,i,inside(ys,out,i,in,size),fits,A.hit(zs,i,n,ok)),
        _ => Unit{})

def query(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+miss: C.Reply) ->
  Again(xs,ys,i,F.query(S.Exact{},ys,i,miss)):
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  +hit : C.Reply = C.Width{F.cached(ys,i),ys}
  +next = Bool.pick(C.Reply,F.hit(ys,i),hit,F.write(i,miss))
  pick(xs,ys,i,X.outside(i,ys),C.Width{0n,ys},Bool.pick(C.Reply,valid,next,C.Failed{}),
    out => _ => E.outside(xs,ys,i,out),
    +in => pick(xs,ys,i,valid,next,C.Failed{},
      ok =>
        +fits = V.right(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i),ok)
        pick(xs,ys,i,F.hit(ys,i),hit,F.write(i,miss),
          yes => _ => E.cached(xs,ys,i,in,fits,yes),
          _ => write(xs,ys,i,miss,in,fits)),
      _ => Unit{}))

def Twice(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Type:
  (&w:Nat -> (&zs:U.Rows() ->
    {R.result(U.Plain{S.Exact{}},xs,ys,i) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {R.result(U.Plain{S.Exact{}},xs,zs,i) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value}))

def repeated(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: C.Reply,
             first: {R.result(U.Plain{S.Exact{}},xs,ys,i) == C.value(xs,r) : S.Value},
             good: O.Outcome(xs,ys,E.bound(xs,ys,i),r),again: Again(xs,ys,i,r)) ->
  Twice(xs,ys,i):
  match r:
    case C.Failed{}: Empty.absurd(Twice(xs,ys,i),good)
    case C.Width{+w,+zs}:
      (+log,_,done,safe) = good
      size = T.read(xs,ys,zs,log,H.Count{},done,safe,{==})
      next : {R.result(U.Plain{S.Exact{}},xs,zs,i) == C.value(xs,C.Width{w,zs}) : S.Value} =
        %again(size) : {R.result(U.Plain{S.Exact{}},xs,zs,i) == C.value(xs,_) : S.Value}
        {==}
      (w,zs,first,next)

def admitted(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,ok: {G.allowed(xs,ys,i) == True{} : Bool}) ->
  Twice(xs,ys,i):
  repeated(xs,ys,i,E.reply(U.Plain{S.Exact{}},xs,ys,i),{==},E.total(xs,ys,i,ok),query(xs,ys,i,E.compute(xs,ys,i)))
