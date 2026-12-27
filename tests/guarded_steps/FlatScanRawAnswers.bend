import Base
import ./FlatScanFlow.bend as C
import ./FlatScanPath.bend as P
import ./FlatScanRawFlow.bend as F
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawQuery.bend as Q
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./FrameRule.bend as H
import ./MemoFlagPublish.bend as B
import ./RegionLoop.bend as L
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def Count(a: R.ABI,ys: K.Rows()) -> Data:
  {S.rows(ys) == S.rows(R.initial(a)) : Nat}

def Returned(body: W.Code,a: R.ABI,+xs: K.Rows(),ys: K.Rows(),ls: W.Locals,j: Nat,m: Nat,n: Nat,r: W.Flow) -> Type:
  {R.finish(Q.child(body,P.owner(a,xs),ys,I.key(xs,j),ls,m,n)) == r : W.Flow}

# The table is supplied at the selected call, not when the four
# bodies are linked. The same saved type index names its current row.
def Answer(body: W.Code,+a: R.ABI,xs: K.Rows(),ls: W.Locals,j: Nat,m: Nat,n: Nat,
           -result: @+ys: K.Rows() -> W.Flow) -> Type:
  @+ys: K.Rows() -> @+same: Count(a,ys) -> Returned(body,a,xs,ys,ls,j,m,n,result(ys))

def ImageAnswer(body: W.Code,a: R.ABI,+mode: K.Mode,+xs: K.Rows(),ls: W.Locals,+j: Nat,m: Nat,n: Nat) -> Type:
  Answer(body,a,xs,ls,j,m,n,+ys => B.end(H.imaged(mode,xs,ys,Z.element(ys,I.key(xs,j)))))

def FixedAnswer(body: W.Code,a: R.ABI,+mode: K.Mode,+xs: K.Rows(),ls: W.Locals,+j: Nat,m: Nat,n: Nat) -> Type:
  Answer(body,a,xs,ls,j,m,n,+ys => B.end(K.fixed(mode,xs,ys,Z.element(ys,I.key(xs,j)))))

def WidthAnswer(body: W.Code,a: R.ABI,+mode: K.Mode,+xs: K.Rows(),ls: W.Locals,+j: Nat,m: Nat,n: Nat) -> Type:
  Answer(body,a,xs,ls,j,m,n,+ys => L.end(H.width(mode,xs,ys,Z.element(ys,I.key(xs,j)))))

def FrameAnswer(body: W.Code,a: R.ABI,+mode: K.Mode,+xs: K.Rows(),ls: W.Locals,+j: Nat,m: Nat,n: Nat) -> Type:
  Answer(body,a,xs,ls,j,m,n,+ys => L.end(Z.frame(mode,xs,ys,Z.element(ys,I.key(xs,j)))))

def CallTurn(ctx: C.Context,body: W.Code,+a: R.ABI,+xs: K.Rows(),ys: K.Rows(),
           ls: W.Locals,i: Nat,+j: Nat,b: Bool,m: Nat,n: Nat,r: Z.Calls) -> Type:
  T.Turn(Q.call(ctx,body,a,xs,ys,ls,j,m,n),P.owner(a,xs),i,Z.decide(I.key(xs,j),V.next(xs,j),b,r))

def fault(+ctx: C.Context,+body: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,
          bad: Returned(body,a,xs,ys,ls,j,m,n,W.Trap{})) ->
  {Q.call(ctx,body,a,xs,ys,ls,j,m,n) == F.see(ctx,W.Trap{},m,n) : W.Flow}:
  F.failed(ctx,Q.child(body,P.owner(a,xs),ys,I.key(xs,j),ls,m,n),I.row(a,xs,ls,j),m,n,bad)
