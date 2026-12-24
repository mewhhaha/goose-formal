import Base
import ./Bits.bend as B
import ./FrameGraph.bend as G
import ./FrameHistory.bend as H
import ./Grid.bend as L
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./RegionGraphFrame.bend as T
import ./Semantics.bend as S
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./TailRule.bend as R
import ./TailSafety.bend as Y

# A positive answer about a tail, computed or read from the cache, always
# belongs to a record that ends in one.
def halves(k: Nat,+x: Nat) -> {B.half(B.high(k,x)) == B.high(k,B.half(x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+k: halves(k,B.half(x))

def certain(+e: Bool,le: L.Le(1n,Bool.pick(Nat,e,1n,0n))) -> {e == True{} : Bool}:
  match e:
    case True{}: {==}
    case False{}: L.absurd({False{} == True{} : Bool},le)

def stored(+m: Bool,+l: Bool,+h: Bool,+e: Bool,+zs: R.Rows(),+r: X.Reply,
           hit: @+a: {m == False{} : Bool} -> @+b: {h == True{} : Bool} -> {e == True{} : Bool},good: Y.Truthful(e,r)) ->
  Y.Truthful(e,X.select(zs,D.cached(m,l,h),r)):
  match m l h:
    case True{} _ _: good
    case False{} False{} False{}: good
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} False{} True{}: %Equal.sym(Bool,e,True{},hit({==},{==})) : {_ == True{} : Bool} {==}

def kept(+t: Bool,+e: Bool,+b: Bool,+zs: R.Rows(),good: {Bool.or(Bool.not(b),e) == True{} : Bool}) ->
  Y.Truthful(e,Bool.pick(X.Reply,t,X.Flagged{b,zs},X.Failed{})):
  match t:
    case True{}: good
    case False{}: {==}

def committed(+i: Nat,+e: Bool,+r: X.Reply,good: Y.Truthful(e,r)) -> Y.Truthful(e,R.commit(i,r)):
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+ts}: kept(Nat.is_lt(i,S.rows(ts)),e,b,R.changed(ts,i,b),good)

def matched(+a: Bool,+b: Bool,x: {Bool.not(a) == False{} : Bool},y: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  match a:
    case True{}: y
    case False{}: Equal.sym(Bool,True{},False{},x)

def picked(+t: Bool,+c: Nat,on: {t == True{} : Bool},le: L.Le(Bool.pick(Nat,t,1n,0n),c)) -> L.Le(1n,c):
  %on : L.Le(Bool.pick(Nat,_,1n,0n),c) le

def either(+a: Bool,+b: Bool,+e: Bool,+x: R.Rows(),+r: X.Reply,good: Y.Truthful(e,r)) ->
  Y.Truthful(e,Bool.pick(X.Reply,a,X.Flagged{False{},x},Bool.pick(X.Reply,b,r,X.Failed{}))):
  match a b:
    case True{} _: {==}
    case False{} True{}: good
    case False{} False{}: {==}

def answer(+n: Nat,+xs: R.Rows(),+ys: R.Rows(),+zs: R.Rows(),+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
           +ok: {Bool.or(Bool.not(G.answered(ys,i)),G.ends(xs,S.row_at(ys,i))) == True{} : Bool}) ->
  Y.Truthful(G.ends(xs,S.row_at(ys,i)),R.run(1n+n,R.Checked{},xs,zs,i)):
  +e = G.ends(xs,S.row_at(ys,i))
  +old = B.high(24n,M.bits(zs,i))
  +r = R.choose(R.Checked{},xs,zs,i,Y.child(n,xs))
  +same = Nat.is_eq(M.tag(zs,i),B.low(32n,i))
  either(X.outside(i,zs),Bool.and(Nat.is_lt(i,S.rows(zs)),K.small(i)),e,zs,X.select(zs,R.lookup(zs,i),R.commit(i,r)),
    stored(Bool.not(same),B.odd(old),B.odd(B.half(old)),e,zs,R.commit(i,r),
      +a => +b => certain(e,picked(F.gate(B.low(32n,i),25n,S.row_at(zs,i)),H.limit(xs,ys,i),
        matched(same,B.test(25n,M.bits(zs,i)),a,(%halves(24n,M.bits(zs,i)) : {B.odd(_) == True{} : Bool} b)),
        (%done : L.Le(F.read(F.Tail{i},_),H.limit(xs,ys,i)) H.answers(xs,ys,log,i,safe,ok)))),
      committed(i,e,r,Y.sound(xs,ys,zs,log,i,done,safe,R.inspect(R.Checked{},xs,zs,i,Y.child(n,xs))))))
