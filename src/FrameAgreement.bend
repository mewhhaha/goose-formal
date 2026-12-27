import Base
import ./FrameCache.bend as F
import ./FrameCases.bend as E
import ./FrameCold.bend as Cold
import ./FrameInvariant.bend as Inv
import ./FrameOutcome.bend as O
import ./FramePosted.bend as Post
import ./FrameRetry.bend as A
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as W
import ./RegionGraphFrame.bend as T
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as B
import ./TailRule.bend as U

# The trace determines whether a result was published and which fields
# it preserved. Keep the evaluator abstract while inspecting that trace.
def Preserves(+xs: U.Rows(),+ys: U.Rows(),v: S.Value) -> Type:
  (&w:Nat -> (&zs:U.Rows() ->
    {v == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {Cold.table(zs) == Cold.table(ys) : U.Rows()} & Cold.Preserved(ys,zs)))

def Query() -> Type:
  @+xs:U.Rows() -> @+ys:U.Rows() -> @+id:Nat -> S.Value

def Publication(~read: Query(),+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+i: Nat) -> Type:
  (&w:Nat -> (&zs:U.Rows() ->
    {read(xs,Cold.table(ys),id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {F.hit(zs,i) == True{} : Bool} &
    {F.cached(zs,i) == w : Nat} &
    {Inv.check(xs,ys,i,w) == True{} : Bool} &
    {read(xs,zs,id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {read(xs,Cold.table(zs),id) == S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value}))

def retained(+xs: U.Rows(),+ys: U.Rows(),+n: Nat,+v: S.Value,+r: W.Reply,
             first: {v == W.value(xs,r) : S.Value},
             good: O.Outcome(xs,ys,n,r)) ->
  Preserves(xs,ys,v):
  match r:
    case W.Failed{}: Empty.absurd(Preserves(xs,ys,v),good)
    case W.Width{+w,+zs}:
      (+log,_,+done,safe) = good
      +safe : T.Safe(xs,ys,log) = safe
      (w,zs,first,Cold.same(xs,ys,zs,log,done,safe),Cold.unchanged(xs,ys,zs,log,done,safe))

def published(~read: Query(),+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+i: Nat,+n: Nat,+r: W.Reply,
              cached: @+zs:U.Rows() -> @in:{X.outside(i,zs) == False{} : Bool} ->
                @hit:{F.hit(zs,i) == True{} : Bool} ->
                {read(xs,zs,id) == W.value(xs,W.Width{F.cached(zs,i),zs}) : S.Value},
              inside: {X.outside(i,Cold.table(ys)) == False{} : Bool},
              +first: {read(xs,Cold.table(ys),id) == W.value(xs,r) : S.Value},
              good: O.Outcome(xs,Cold.table(ys),n,r),
              post: Post.Posted(i,r),
              cert: Inv.Checked(i,E.compute(xs,Cold.table(ys),i),r)) ->
  Publication(~read,xs,ys,id,i):
  match r:
    case W.Failed{}: Empty.absurd(Publication(~read,xs,ys,id,i),good)
    case W.Width{+w,+zs}:
      (+log,_,done,safe) = good
      (+hit,exact) = post
      +done : T.Done(xs,Cold.table(ys),zs,log) = done
      +safe : T.Safe(xs,Cold.table(ys),log) = safe
      +exact : {F.cached(zs,i) == w : Nat} = exact
      +start = Cold.table(ys)
      +answer : S.Value = S.Good{S.Pair{S.Word{w},D.record(xs,zs)}}
      live = A.inside(start,zs,i,inside,T.read(xs,start,zs,log,B.Count{},done,safe,{==}))
      warm : {read(xs,zs,id) == answer : S.Value} =
        %exact : {read(xs,zs,id) == W.value(xs,W.Width{_,zs}) : S.Value}
        cached(zs,live,hit)
      same = Equal.trans(U.Rows(),Cold.table(zs),Cold.table(start),start,
        Cold.same(xs,start,zs,log,done,safe),Cold.idempotent(ys))
      cold : {read(xs,Cold.table(zs),id) == answer : S.Value} =
        %Equal.sym(U.Rows(),Cold.table(zs),start,same) : {read(xs,_,id) == answer : S.Value}
        first
      (w,zs,first,hit,exact,cert,warm,cold)
