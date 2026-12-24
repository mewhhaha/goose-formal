import Base
import ./Bounds.bend as N
import ./FrameGraph.bend as G
import ./FrameProbe.bend as P
import ./FrameWrite.bend as W
import ./Grid.bend as L
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./WidthEffect.bend as Q
import ./RegionCache.bend as C
import ./FrameCache.bend as K
import ./RegionGraphFrame.bend as T
import ./RegionJoin.bend as A
import ./RegionRows.bend as M
import ./SignedMath.bend as Y
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./TailRule.bend as R

# An image query answers from the class and image bits only.
def imaged(+xs: R.Rows(),+ys: R.Rows(),+k: Nat,+q: F.Probe,+r: X.Reply,done: {X.run(S.Exact{},xs,ys,k) == r : X.Reply},
           safe: {F.observable(q) == True{} : Bool}) -> {F.read(q,T.table(ys,r)) == F.read(q,ys) : Nat}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}:
      %done : M.ImageHeld(q,F.read(q,ys),_)
      M.observe(q,S.Exact{},xs,ys,k,safe)

def moved(+a: Nat,+b: Nat,+c: Nat,same: {a == b : Nat},ok: L.Le(b,c)) -> L.Le(a,c):
  %Equal.sym(Nat,a,b,same) : L.Le(_,c)
  ok

def less(+a: Nat,+b: Nat,ok: {Nat.is_le(a,b) == True{} : Bool}) -> L.Le(a,b):
  Y.at_most(a,b,%Equal.sym(Bool,Nat.is_le(a,b),True{},ok) : N.Truth(_) Unit{})

# Another certificate for the same type charges the same amount.
def repeat(+s: S.Schedule,+t: S.Schedule,+xs: R.Rows(),+ys: R.Rows(),+i: Nat,+n: Nat,
           +own: {T.allows(Q.Frame{i,n,s},xs,ys) == True{} : Bool},+shape: {J.valid(t,True{}) == True{} : Bool},
           +ok: {G.query(t,xs,ys,i) == True{} : Bool}) -> L.Le(S.frame_size(n),G.score(t,xs,ys,i)):
  +a = J.valid(s,True{})
  +b = G.query(s,xs,ys,i)
  +c = Nat.is_le(S.frame_size(n),G.score(s,xs,ys,i))
  +both = U.right(a,Bool.and(b,c),own)
  %G.agree(s,t,True{},xs,ys,U.left(a,Bool.and(b,c),own),shape)(False{},False{},D.At{i},U.left(b,c,both),ok) :
    L.Le(S.frame_size(n),_)
  less(S.frame_size(n),G.score(s,xs,ys,i),U.right(b,c,both))

def capped(+old: Nat,+x: Nat) -> L.Le(old,S.region_max(old,x)):
  A.maxLeft(old,x)

def asked(+s: S.Schedule,+xs: R.Rows(),+ys: R.Rows(),+zs: R.Rows(),+op: Q.Query,+i: Nat,
          +shape: {J.valid(s,True{}) == True{} : Bool},+ok: {G.query(s,xs,ys,i) == True{} : Bool},
          +own: {T.allows(op,xs,ys) == True{} : Bool},old: L.Le(F.read(F.Frame{i},zs),G.score(s,xs,ys,i))) ->
  L.Le(F.read(F.Frame{i},Q.apply(op,xs,zs)),G.score(s,xs,ys,i)):
  match op:
    case Q.Size{+k}: moved(F.read(F.Frame{i},Q.apply(Q.Size{k},xs,zs)),F.read(F.Frame{i},zs),G.score(s,xs,ys,i),Q.kept(Q.Size{k},F.Frame{i},xs,zs,{==}),old)
    case Q.Fixed{+k}: moved(F.read(F.Frame{i},Q.apply(Q.Fixed{k},xs,zs)),F.read(F.Frame{i},zs),G.score(s,xs,ys,i),Q.kept(Q.Fixed{k},F.Frame{i},xs,zs,{==}),old)
    case Q.Relative{+k}: moved(F.read(F.Frame{i},Q.apply(Q.Relative{k},xs,zs)),F.read(F.Frame{i},zs),G.score(s,xs,ys,i),Q.kept(Q.Relative{k},F.Frame{i},xs,zs,{==}),old)
    case Q.Run{+k}: moved(F.read(F.Frame{i},Q.apply(Q.Run{k},xs,zs)),F.read(F.Frame{i},zs),G.score(s,xs,ys,i),Q.kept(Q.Run{k},F.Frame{i},xs,zs,{==}),old)
    case Q.Answer{+k,+b}: moved(F.read(F.Frame{i},Q.apply(Q.Answer{k,b},xs,zs)),F.read(F.Frame{i},zs),G.score(s,xs,ys,i),Q.kept(Q.Answer{k,b},F.Frame{i},xs,zs,{==}),old)
    case Q.Frame{+k,+n,+t}:
      W.frame(zs,k,i,n,G.score(s,xs,ys,i),
        +same => repeat(t,s,xs,ys,i,n,%same : {T.allows(Q.Frame{_,n,t},xs,ys) == True{} : Bool} own,shape,ok),old)

# A frame in any later table fits the bound that the first table gives it.
def history(+sub: S.Schedule,+rest: S.Schedule,+xs: R.Rows(),+ys: R.Rows(),+log: T.Trace,+i: Nat,
            +safe: T.Safe(xs,ys,log),+shape: {J.valid(S.Query{S.Visit{sub,rest}},True{}) == True{} : Bool},
            +ok: {G.query(S.Query{S.Visit{sub,rest}},xs,ys,i) == True{} : Bool},+out: {X.outside(i,ys) == False{} : Bool}) ->
  L.Le(F.read(F.Frame{i},T.apply(xs,ys,log)),G.score(S.Query{S.Visit{sub,rest}},xs,ys,i)):
  match log:
    case T.Start{}:
      +old = G.cached(ys,i)
      +cost = G.cost(sub,rest,xs,ys,S.row_at(ys,i))
      %Equal.sym(Nat,G.score(S.Query{S.Visit{sub,rest}},xs,ys,i),Bool.pick(Nat,X.outside(i,ys),0n,S.region_max(old,cost)),G.amount(sub,rest,xs,ys,i)) :
        L.Le(old,_)
      %Equal.sym(Bool,X.outside(i,ys),False{},out) : L.Le(old,Bool.pick(Nat,_,0n,S.region_max(old,cost)))
      capped(old,cost)
    case T.Image{+prev,+k}:
      +zs = T.apply(xs,ys,prev)
      +r = X.run(S.Exact{},xs,zs,k)
      moved(F.read(F.Frame{i},T.table(zs,r)),F.read(F.Frame{i},zs),G.score(S.Query{S.Visit{sub,rest}},xs,ys,i),
        imaged(xs,zs,k,F.Frame{i},r,{==},{==}),history(sub,rest,xs,ys,prev,i,safe,shape,ok,out))
    case T.Query{+prev,+op}:
      +zs = T.apply(xs,ys,prev)
      asked(S.Query{S.Visit{sub,rest}},xs,ys,zs,op,i,shape,ok,U.left(T.allows(op,xs,ys),T.safe(xs,ys,prev),safe),
        history(sub,rest,xs,ys,prev,i,U.right(T.allows(op,xs,ys),T.safe(xs,ys,prev),safe),shape,ok,out))
    case T.Write{+prev,+k,+w,+t}:
      +zs = T.apply(xs,ys,prev)
      moved(F.read(F.Frame{i},C.changed(zs,k,w)),F.read(F.Frame{i},zs),G.score(S.Query{S.Visit{sub,rest}},xs,ys,i),
        P.region(F.Frame{i},zs,k,w,{==}),
        history(sub,rest,xs,ys,prev,i,U.left(T.safe(xs,ys,prev),T.limit(t,xs,ys,k,w),safe),shape,ok,out))

# The same for a stored answer that a type ends in a growing tail.
def limit(+xs: R.Rows(),+ys: R.Rows(),+i: Nat) -> Nat:
  Bool.pick(Nat,G.ends(xs,S.row_at(ys,i)),1n,0n)

def truth(+b: Bool,+e: Bool,own: {Bool.or(Bool.not(b),e) == True{} : Bool},yes: {b == True{} : Bool}) -> L.Le(1n,Bool.pick(Nat,e,1n,0n)):
  match b e:
    case True{} True{}: Unit{}
    case True{} False{}: U.impossible(Empty,own)
    case False{} _: U.impossible(L.Le(1n,Bool.pick(Nat,e,1n,0n)),yes)

def told(+xs: R.Rows(),+ys: R.Rows(),+zs: R.Rows(),+op: Q.Query,+i: Nat,
         +own: {T.allows(op,xs,ys) == True{} : Bool},old: L.Le(F.read(F.Tail{i},zs),limit(xs,ys,i))) ->
  L.Le(F.read(F.Tail{i},Q.apply(op,xs,zs)),limit(xs,ys,i)):
  match op:
    case Q.Size{+k}: moved(F.read(F.Tail{i},Q.apply(Q.Size{k},xs,zs)),F.read(F.Tail{i},zs),limit(xs,ys,i),Q.kept(Q.Size{k},F.Tail{i},xs,zs,{==}),old)
    case Q.Fixed{+k}: moved(F.read(F.Tail{i},Q.apply(Q.Fixed{k},xs,zs)),F.read(F.Tail{i},zs),limit(xs,ys,i),Q.kept(Q.Fixed{k},F.Tail{i},xs,zs,{==}),old)
    case Q.Relative{+k}: moved(F.read(F.Tail{i},Q.apply(Q.Relative{k},xs,zs)),F.read(F.Tail{i},zs),limit(xs,ys,i),Q.kept(Q.Relative{k},F.Tail{i},xs,zs,{==}),old)
    case Q.Run{+k}: moved(F.read(F.Tail{i},Q.apply(Q.Run{k},xs,zs)),F.read(F.Tail{i},zs),limit(xs,ys,i),Q.kept(Q.Run{k},F.Tail{i},xs,zs,{==}),old)
    case Q.Answer{+k,+b}:
      W.tail(zs,k,i,b,limit(xs,ys,i),
        +same => +yes => truth(b,G.ends(xs,S.row_at(ys,i)),%same : {T.allows(Q.Answer{_,b},xs,ys) == True{} : Bool} own,yes),old)
    case Q.Frame{+k,+n,+t}: moved(F.read(F.Tail{i},Q.apply(Q.Frame{k,n,t},xs,zs)),F.read(F.Tail{i},zs),limit(xs,ys,i),Q.kept(Q.Frame{k,n,t},F.Tail{i},xs,zs,{==}),old)

def early(+hit: Bool,+e: Bool,ok: {Bool.or(Bool.not(hit),e) == True{} : Bool}) -> L.Le(Bool.pick(Nat,hit,1n,0n),Bool.pick(Nat,e,1n,0n)):
  match hit e:
    case True{} True{}: Unit{}
    case True{} False{}: U.impossible(Empty,ok)
    case False{} _: Unit{}

def answers(+xs: R.Rows(),+ys: R.Rows(),+log: T.Trace,+i: Nat,+safe: T.Safe(xs,ys,log),
            +ok: {Bool.or(Bool.not(G.answered(ys,i)),G.ends(xs,S.row_at(ys,i))) == True{} : Bool}) ->
  L.Le(F.read(F.Tail{i},T.apply(xs,ys,log)),limit(xs,ys,i)):
  match log:
    case T.Start{}: early(G.answered(ys,i),G.ends(xs,S.row_at(ys,i)),ok)
    case T.Image{+prev,+k}:
      +zs = T.apply(xs,ys,prev)
      +r = X.run(S.Exact{},xs,zs,k)
      moved(F.read(F.Tail{i},T.table(zs,r)),F.read(F.Tail{i},zs),limit(xs,ys,i),
        imaged(xs,zs,k,F.Tail{i},r,{==},{==}),answers(xs,ys,prev,i,safe,ok))
    case T.Query{+prev,+op}:
      +zs = T.apply(xs,ys,prev)
      told(xs,ys,zs,op,i,U.left(T.allows(op,xs,ys),T.safe(xs,ys,prev),safe),
        answers(xs,ys,prev,i,U.right(T.allows(op,xs,ys),T.safe(xs,ys,prev),safe),ok))
    case T.Write{+prev,+k,+w,+t}:
      +zs = T.apply(xs,ys,prev)
      moved(F.read(F.Tail{i},C.changed(zs,k,w)),F.read(F.Tail{i},zs),limit(xs,ys,i),
        P.region(F.Tail{i},zs,k,w,{==}),answers(xs,ys,prev,i,U.left(T.safe(xs,ys,prev),T.limit(t,xs,ys,k,w),safe),ok))
