import Base
import ./FlatScanRule.bend as Z
import ./FrameRule.bend as F
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageRule.bend as V
import ./TailRule.bend as K

# A graph check may fail when the underlying query would answer. Only
# plain failures below imply faults in the unguarded source and model.
def image(+m: K.Mode,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
          same: {m == K.Plain{p} : K.Mode},
          failed: {F.imaged(m,xs,ys,i) == X.Failed{} : X.Reply}) ->
  {X.result(p,xs,ys,i) == S.Fault{} : S.Value}:
  +r = X.run(p,xs,ys,i)
  Equal.cong(X.Reply,S.Value,v => X.value(xs,v),r,X.Failed{},
    (%same : {F.imaged(_,xs,ys,i) == X.Failed{} : X.Reply}
      failed))

def fixed(+m: K.Mode,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
          same: {m == K.Plain{p} : K.Mode},
          failed: {K.fixed(m,xs,ys,i) == X.Failed{} : X.Reply}) ->
  {V.result(p,xs,ys,i) == S.Fault{} : S.Value}:
  +r = V.run(V.plan(xs,ys),p,xs,ys,D.At{i})
  Equal.cong(X.Reply,S.Value,v => X.value(xs,v),r,X.Failed{},
    (%same : {K.fixed(_,xs,ys,i) == X.Failed{} : X.Reply}
      failed))

def width(+m: K.Mode,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
          same: {m == K.Plain{p} : K.Mode},
          failed: {F.width(m,xs,ys,i) == C.Failed{} : C.Reply}) ->
  {R.result(p,xs,ys,i) == S.Fault{} : S.Value}:
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +r = R.run(s,p,1n,xs,ys,D.At{i},0n)
  Equal.cong(C.Reply,S.Value,v => C.value(xs,v),r,C.Failed{},
    (%same : {F.width(_,xs,ys,i) == C.Failed{} : C.Reply}
      failed))

def frame(+m: K.Mode,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
          same: {m == K.Plain{p} : K.Mode},
          failed: {Z.frame(m,xs,ys,i) == C.Failed{} : C.Reply}) ->
  {F.result(K.Plain{p},xs,ys,i) == S.Fault{} : S.Value}:
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +r = F.run(s,K.Plain{p},F.Owner{},xs,ys,D.At{i},0n)
  Equal.cong(C.Reply,S.Value,v => C.value(xs,v),r,C.Failed{},
    (%same : {Z.frame(_,xs,ys,i) == C.Failed{} : C.Reply}
      failed))
