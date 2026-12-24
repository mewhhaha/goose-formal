import Base
import ./FrameMagnitude.bend as A
import ./Grid.bend as L
import ./RegionCache.bend as C
import ./RegionGraphFrame.bend as T
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./FrameRule.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeTotal.bend as U
import ./TailRule.bend as K

# A successful step names its history and stays within its share of the
# bound. Everything is signed and has 64 bits.
def Outcome(+xs: K.Rows(),+ys: K.Rows(),n: Nat,r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Empty
    case C.Width{w,zs}: &log:T.Trace -> A.Fits(w,n) & T.Done(xs,ys,zs,log) & T.Safe(xs,ys,log)

def raised(+xs: K.Rows(),+ys: K.Rows(),+m: Nat,+n: Nat,+r: C.Reply,le: L.Le(m,n),ok: Outcome(xs,ys,m,r)) -> Outcome(xs,ys,n,r):
  match r:
    case C.Failed{}: ok
    case C.Width{+w,_}:
      (log,fit,done,safe) = ok
      (log,M.grow(w,m,n,fit,le),done,safe)

def pick(+xs: K.Rows(),+ys: K.Rows(),+n: Nat,+b: Bool,+x: C.Reply,+y: C.Reply,
         yes: @+ok: {b == True{} : Bool} -> Outcome(xs,ys,n,x),no: @+ok: {b == False{} : Bool} -> Outcome(xs,ys,n,y)) ->
  Outcome(xs,ys,n,Bool.pick(C.Reply,b,x,y)):
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def only(+xs: K.Rows(),+ys: K.Rows(),+n: Nat,+b: Bool,+x: C.Reply,ok: {b == True{} : Bool},good: Outcome(xs,ys,n,x)) ->
  Outcome(xs,ys,n,Bool.pick(C.Reply,b,x,C.Failed{})):
  %Equal.sym(Bool,b,True{},ok) : Outcome(xs,ys,n,Bool.pick(C.Reply,_,x,C.Failed{}))
  good

# A stored number that fits a small bound is a signed 64-bit word.
def word_by(+x: Nat,+n: Nat,+bad: Bool,test: {Z.high(64n,x) == bad : Bool},
            le: L.Le(Bool.pick(Nat,bad,x,S.region_abs(x)),n),+small: A.Small(n)) -> A.Fits(x,n):
  match bad:
    case True{}:
      U.impossible(A.Fits(x,n),Equal.trans(Bool,False{},Z.high(64n,x),True{},
        Equal.sym(Bool,Z.high(64n,x),False{},M.room(1n,63n,64n,x,{==},M.limit(63n,x,n,le,small))),test))
    case False{}: M.fit(x,n,M.below(64n,x,test),le)

def word(+x: Nat,+n: Nat,le: L.Le(S.frame_size(x),n),+small: A.Small(n)) -> A.Fits(x,n):
  word_by(x,n,Z.high(64n,x),{==},le,small)

def before(a: Nat,+b: Nat) -> L.Le(a,Nat.add(a,b)):
  match a:
    case 0n: Unit{}
    case 1n+a: before(a,b)

def behind(+a: Nat,+b: Nat) -> L.Le(b,Nat.add(a,b)):
  L.right(b,0n,a,Unit{})

def within(+a: Nat,+m: Nat,+n: Nat,+small: A.Small(Nat.add(a,n)),le: L.Le(m,n)) -> A.Small(Nat.add(a,m)):
  A.down(Nat.add(a,m),Nat.add(a,n),L.left(a,m,n,le),small)

def larger(+t: Bool,+a: Nat,+b: Nat) -> L.Le(Bool.pick(Nat,t,b,a),Nat.add(a,b)):
  match t:
    case True{}: behind(a,b)
    case False{}: before(a,b)

def join(+a: Nat,+b: Nat) -> L.Le(S.region_max(a,b),Nat.add(a,b)):
  larger(Nat.is_lt(a,b),a,b)

def plus(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+a: Nat,+b: Nat,+m: Nat,+n: Nat,
         +left: A.Fits(a,m),+right: A.Fits(b,n),+small: A.Small(Nat.add(m,n)),
         done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log)) -> Outcome(xs,ys,Nat.add(m,n),E.plus(S.Exact{},a,b,zs)):
  %Equal.sym(C.Reply,E.plus(S.Exact{},a,b,zs),C.Width{S.sum(64n,a,b),zs},A.plus(a,b,m,n,zs,left,right,small)) : Outcome(xs,ys,Nat.add(m,n),_)
  (log,M.sum_at(63n,a,b,m,n,left,right,small),done,safe)

def minus(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+a: Nat,+b: Nat,+m: Nat,+n: Nat,
          +left: A.Fits(a,m),+right: A.Fits(b,n),+small: A.Small(Nat.add(m,n)),
          done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log)) ->
  Outcome(xs,ys,Nat.add(m,n),R.add(S.calculate(S.Minus{},False{},S.Exact{},S.word(a),S.word(b)),zs)):
  %Equal.sym(C.Reply,R.add(S.calculate(S.Minus{},False{},S.Exact{},S.word(a),S.word(b)),zs),C.Width{S.difference(64n,a,b),zs},
      A.minus(a,b,m,n,zs,left,right,small)) : Outcome(xs,ys,Nat.add(m,n),_)
  (log,A.less(63n,a,b,m,n,left,right,small),done,safe)

def add(+xs: K.Rows(),+ys: K.Rows(),+acc: Nat,+a: Nat,+n: Nat,+r: C.Reply,+fit: A.Fits(acc,a),
        +small: A.Small(Nat.add(a,n)),ok: Outcome(xs,ys,n,r)) -> Outcome(xs,ys,Nat.add(a,n),E.add(S.Exact{},acc,r)):
  match r:
    case C.Failed{}: ok
    case C.Width{+w,+zs}:
      (+log,+right,+done,safe) = ok
      plus(xs,ys,zs,log,acc,w,a,n,fit,right,small,done,safe)

def largest(+xs: K.Rows(),+ys: K.Rows(),+acc: Nat,+a: Nat,+n: Nat,+r: C.Reply,+fit: A.Fits(acc,a),
            ok: Outcome(xs,ys,n,r)) -> Outcome(xs,ys,Nat.add(a,n),E.largest(acc,r)):
  match r:
    case C.Failed{}: ok
    case C.Width{+w,+zs}:
      (log,right,done,safe) = ok
      (log,M.grow(R.maximum(acc,w),S.region_max(a,n),Nat.add(a,n),
        M.maximum(Cmp.is_gt(Z.compare(w,acc)),acc,w,a,n,fit,right),join(a,n)),done,safe)
