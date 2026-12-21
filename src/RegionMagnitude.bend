import Base
import ./Arithmetic.bend as U
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./FloatFold.bend as F
import ./Grid.bend as G
import ./Narrowing.bend as N
import ./Positive.bend as P
import ./RegionCache.bend as W
import ./RegionCacheFrame.bend as E
import ./RegionRule.bend as Q
import ./RegionInterval.bend as I
import ./RegionJoin.bend as J
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as V
import ./Signed.bend as Z
import ./SignedMath.bend as M
import ./SignedOrder.bend as O
import ./SizeClass.bend as D
import ./SizeTotal.bend as Y
import ./Slices.bend as L
import ./Threshold.bend as T

# A valid word and a bound on its signed magnitude. A negative cache
# entry can participate in the same proof as a computed nonnegative width.
def Fits(+x: Nat,n: Nat) -> Data:
  {Bool.and(Bool.not(Z.high(64n,x)),Nat.is_le(S.region_abs(x),n)) == True{} : Bool}

def mark(+k: Nat,+x: Nat,word: Z.Below(x,Z.weight(k))) -> {Bool.not(Z.high(k,x)) == True{} : Bool}:
  %Equal.sym(Bool,Bool.not(Z.high(k,x)),Nat.is_lt(x,Z.weight(k)),Z.within(k,x)) : {_ == True{} : Bool}
  R.smaller(x,Z.weight(k),word)

def fit(+x: Nat,+n: Nat,word: Z.Below(x,Z.weight(64n)),abs: G.Le(S.region_abs(x),n)) -> Fits(x,n):
  T.both(Bool.not(Z.high(64n,x)),Nat.is_le(S.region_abs(x),n),
    mark(64n,x,word),T.le(S.region_abs(x),n,abs))

def zero(+n: Nat) -> Fits(0n,n):
  fit(0n,n,Unit{},Unit{})

def one(+n: Nat,ok: G.Le(1n,n)) -> Fits(1n,n):
  fit(1n,n,Unit{},ok)

def bits(+x: Nat,+n: Nat,p: Fits(x,n)) -> Z.Below(x,Z.weight(64n)):
  +a = Bool.not(Z.high(64n,x))
  P.below(64n,x,%Equal.sym(Bool,a,True{},E.first(a,Nat.is_le(S.region_abs(x),n),p)) : {S.bit(_) == S.bit(True{}) : S.Value} {==})

def magnitude(+x: Nat,+n: Nat,p: Fits(x,n)) -> G.Le(S.region_abs(x),n):
  M.at_most(S.region_abs(x),n,E.second(Bool.not(Z.high(64n,x)),Nat.is_le(S.region_abs(x),n),p))

def grow(+x: Nat,+m: Nat,+n: Nat,+p: Fits(x,m),le: G.Le(m,n)) -> Fits(x,n):
  fit(x,n,bits(x,m,p),G.chain(S.region_abs(x),m,n,magnitude(x,m,p),le))

def below(+k: Nat,+x: Nat,small: {Z.high(k,x) == False{} : Bool}) -> Z.Below(x,Z.weight(k)):
  %small : O.Half(_,Z.weight(k),x)
  O.sign(k,x)

def clear(+k: Nat,+x: Nat,lt: Z.Below(x,Z.weight(k))) -> {Z.high(k,x) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,Z.weight(k)),Z.sign_threshold(k,x)) : {_ == False{} : Bool}
  %Equal.sym(Cmp,Nat.cmp(x,Z.weight(k)),LT{},O.less(x,Z.weight(k),lt)) : {Cmp.is_ge(_) == False{} : Bool}
  {==}

def wider(+k: Nat,+extra: Nat,+t: Nat,+x: Nat,eq: {1n+Nat.add(k,extra) == t : Nat},
          small: {Z.high(1n+k,x) == False{} : Bool}) ->
  {Z.high(t,B.extend(k,extra,x)) == False{} : Bool}:
  %eq : {Z.high(_,B.extend(k,extra,x)) == False{} : Bool}
  clear(1n+Nat.add(k,extra),B.extend(k,extra,x),A.extension_fits(k,extra,x,below(1n+k,x,small)))

# A malformed raw value is its own charge. It exceeds every valid
# budget, so the admitted branch is always a genuine i32 read.
def from_raw(+raw: Nat,+n: Nat,+bad: Bool,test: {Z.high(32n,raw) == bad : Bool},
             le: G.Le(Bool.pick(Nat,bad,raw,S.region_abs(S.link(True{},raw))),n),
             small: {Z.high(31n,n) == False{} : Bool}) -> Fits(S.link(True{},raw),n):
  match bad:
    case True{}:
      Y.impossible(Fits(S.link(True{},raw),n),
        Equal.trans(Bool,False{},Z.high(32n,raw),True{},
          Equal.sym(Bool,Z.high(32n,raw),False{},clear(32n,raw,
            P.extend(31n,raw,F.strict(raw,n,Z.weight(31n),le,below(31n,n,small))))),test))
    case False{}:
      fit(S.link(True{},raw),n,below(64n,S.link(True{},raw),wider(31n,32n,64n,raw,{==},test)),le)

def hit(+raw: Nat,+n: Nat,le: G.Le(S.region_charge(raw),n),
        small: {Z.high(31n,n) == False{} : Bool}) -> Fits(S.link(True{},raw),n):
  from_raw(raw,n,Z.high(32n,raw),{==},le,small)

# A negative i64 x with magnitude d+1 has bit pattern complement(d).
# Restricting and extending this pattern is exact when d fits 31 bits.
def distance(+k: Nat,+x: Nat,word: Z.Below(x,Z.weight(k))) ->
  {Nat.sub(Z.weight(k),x) == 1n+C.word(k,True{},x) : Nat}:
  +d = C.word(k,True{},x)
  %C.negative(k,x) : {Nat.sub(1n+_,x) == 1n+d : Nat}
  %Equal.sym(Nat,B.low(k,x),x,B.recover(k,x,word)) : {Nat.sub(Nat.add(1n+d,_),x) == 1n+d : Nat}
  %A.swap(x,1n+d) : {Nat.sub(_,x) == 1n+d : Nat}
  L.cancel(x,1n+d)

def encoded(+k: Nat,+extra: Nat,+s: Bool,+d: Nat,bound: {Z.high(k,d) == False{} : Bool}) ->
  {B.extend(k,extra,B.low(1n+k,C.word(1n+Nat.add(k,extra),s,d))) == C.word(1n+Nat.add(k,extra),s,d) : Nat}:
  +bound = bound
  +w = C.word(1n+k,s,d)
  %Equal.sym(Nat,B.low(1n+k,C.word(1n+Nat.add(k,extra),s,d)),w,C.lower(1n+k,extra,s,d)) :
    {B.extend(k,extra,_) == C.word(1n+Nat.add(k,extra),s,d) : Nat}
  %Equal.sym(Bool,Z.high(k,w),s,C.sign(k,s,d,below(k,d,bound))) :
    {B.fill(_,1n+k,extra,w) == C.word(1n+Nat.add(k,extra),s,d) : Nat}
  C.widen(1n+k,extra,s,d,P.extend(k,d,below(k,d,bound)))

def signed(+k: Nat,+extra: Nat,+x: Nat,+s: Bool,
           +word: {Z.high(1n+Nat.add(k,extra),x) == False{} : Bool},
           bound: Z.Below(S.absolute_at(Nat.add(k,extra),s,x),Z.weight(k))) ->
  {B.extend(k,extra,B.low(1n+k,x)) == x : Nat}:
  match s:
    case False{}:
      +width : Nat = 1n+Nat.add(k,extra)
      %B.recover(width,x,below(width,x,word)) : {B.extend(k,extra,B.low(1n+k,_)) == _ : Nat}
      %C.plain(width,x) : {B.extend(k,extra,B.low(1n+k,_)) == _ : Nat}
      encoded(k,extra,False{},x,clear(k,x,bound))
    case True{}:
      +width : Nat = 1n+Nat.add(k,extra)
      +d = C.word(width,True{},x)
      +limit = clear(k,d,B.lower(d,Z.weight(k),
        %distance(width,x,below(width,x,word)) : Z.Below(_,Z.weight(k)) bound))
      %B.recover(width,x,below(width,x,word)) : {B.extend(k,extra,B.low(1n+k,_)) == _ : Nat}
      %C.inverse(width,True{},x) : {B.extend(k,extra,B.low(1n+k,_)) == _ : Nat}
      encoded(k,extra,True{},d,limit)

def signed_at(+k: Nat,+extra: Nat,+t: Nat,+x: Nat,+s: Bool,eq: {Nat.add(k,extra) == t : Nat}) ->
  {Z.high(1n+t,x) == False{} : Bool} -> {Z.high(k,S.absolute_at(t,s,x)) == False{} : Bool} ->
  {B.extend(k,extra,B.low(1n+k,x)) == x : Nat}:
  %eq : ({Z.high(1n+_,x) == False{} : Bool} -> {Z.high(k,S.absolute_at(_,s,x)) == False{} : Bool} ->
    {B.extend(k,extra,B.low(1n+k,x)) == x : Nat})
  +word => bound => signed(k,extra,x,s,word,below(k,S.absolute_at(Nat.add(k,extra),s,x),bound))

def limit(+k: Nat,+x: Nat,+n: Nat,le: G.Le(x,n),small: {Z.high(k,n) == False{} : Bool}) ->
  {Z.high(k,x) == False{} : Bool}:
  clear(k,x,F.strict(x,n,Z.weight(k),le,below(k,n,small)))

def restored(+x: Nat,+n: Nat,+p: Fits(x,n),small: {Z.high(31n,n) == False{} : Bool}) ->
  {B.extend(31n,32n,B.low(32n,x)) == x : Nat}:
  signed_at(31n,32n,63n,x,Z.high(63n,x),{==})(clear(64n,x,bits(x,n,p)),
    limit(31n,S.region_abs(x),n,magnitude(x,n,p),small))

def valid(+x: Nat,+n: Nat,p: Fits(x,n),small: {Z.high(31n,n) == False{} : Bool}) ->
  {D.valid_key(S.Exact{},x) == True{} : Bool}:
  +w = B.extend(31n,32n,B.low(32n,x))
  %Equal.sym(Bool,S.fits32(S.word(x)),Nat.is_eq(w,x),N.signed32(x)) : {_ == True{} : Bool}
  %Equal.sym(Nat,w,x,restored(x,n,p,small)) : {Nat.is_eq(_,x) == True{} : Bool}
  V.reflexive(x)

def charge(+x: Nat,+n: Nat,p: Fits(x,n),small: {Z.high(31n,n) == False{} : Bool}) ->
  {S.region_charge(B.low(32n,x)) == S.region_abs(x) : Nat}:
  +raw = B.low(32n,x)
  %Equal.sym(Bool,Z.high(32n,raw),False{},clear(32n,raw,B.low_fits(32n,x))) :
    {Bool.pick(Nat,_,raw,S.region_abs(S.link(True{},raw))) == S.region_abs(x) : Nat}
  %restored(x,n,p,small) : {S.region_abs(S.link(True{},raw)) == S.region_abs(_) : Nat}
  {==}

# Addition uses both ends of the interval around the signed midpoint.
# Work at a symbolic word width until the final i64 specialization.
def floor(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,
          wa: Z.Below(a,Z.weight(1n+k)),wb: Z.Below(b,Z.weight(1n+k)),
          ma: G.Le(S.absolute_at(k,Z.high(k,a),a),m),mb: G.Le(S.absolute_at(k,Z.high(k,b),b),n)) ->
  G.Le(Nat.add(Z.weight(k),Z.weight(k)),Nat.add(Nat.add(S.rank(k,a),S.rank(k,b)),Nat.add(m,n))):
  I.floor(Z.weight(k),S.rank(k,a),S.rank(k,b),m,n,
    I.lower(k,a,Z.high(k,a),m,wa,O.sign(k,a),ma),I.lower(k,b,Z.high(k,b),n,wb,O.sign(k,b),mb))

def ceiling(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,
            wa: Z.Below(a,Z.weight(1n+k)),wb: Z.Below(b,Z.weight(1n+k)),
            ma: G.Le(S.absolute_at(k,Z.high(k,a),a),m),mb: G.Le(S.absolute_at(k,Z.high(k,b),b),n)) ->
  G.Le(Nat.add(S.rank(k,a),S.rank(k,b)),Nat.add(Nat.add(Z.weight(k),Z.weight(k)),Nat.add(m,n))):
  I.ceiling(Z.weight(k),S.rank(k,a),S.rank(k,b),m,n,
    I.upper(k,a,Z.high(k,a),m,wa,O.sign(k,a),ma),I.upper(k,b,Z.high(k,b),n,wb,O.sign(k,b),mb))

def room(+extra: Nat,+k: Nat,+t: Nat,+x: Nat,eq: {Nat.add(extra,k) == t : Nat},p: {Z.high(k,x) == False{} : Bool}) ->
  {Z.high(t,x) == False{} : Bool}:
  %eq : {Z.high(_,x) == False{} : Bool}
  clear(Nat.add(extra,k),x,P.widen(extra,k,x,below(k,x,p)))

def Bound(+k: Nat,+x: Nat,n: Nat) -> Data:
  {Bool.and(Bool.not(Z.high(1n+k,x)),Nat.is_le(S.absolute_at(k,Z.high(k,x),x),n)) == True{} : Bool}

def word_at(+k: Nat,+x: Nat,+n: Nat,p: Bound(k,x,n)) -> Z.Below(x,Z.weight(1n+k)):
  +a = Bool.not(Z.high(1n+k,x))
  +b = Nat.is_le(S.absolute_at(k,Z.high(k,x),x),n)
  P.below(1n+k,x,%Equal.sym(Bool,a,True{},E.first(a,b,p)) : {S.bit(_) == S.bit(True{}) : S.Value} {==})

def abs_at(+k: Nat,+x: Nat,+n: Nat,p: Bound(k,x,n)) -> G.Le(S.absolute_at(k,Z.high(k,x),x),n):
  +d = S.absolute_at(k,Z.high(k,x),x)
  M.at_most(d,n,E.second(Bool.not(Z.high(1n+k,x)),Nat.is_le(d,n),p))

def bound(+k: Nat,+x: Nat,+n: Nat,word: Z.Below(x,Z.weight(1n+k)),abs: G.Le(S.absolute_at(k,Z.high(k,x),x),n)) ->
  Bound(k,x,n):
  +d = S.absolute_at(k,Z.high(k,x),x)
  T.both(Bool.not(Z.high(1n+k,x)),Nat.is_le(d,n),mark(1n+k,x,word),T.le(d,n,abs))

def safe_at(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: Bound(k,a,m),+right: Bound(k,b,n),
         small: {Z.high(k,Nat.add(m,n)) == False{} : Bool}) ->
  {S.safe(S.Plus{},k,a,b) == True{} : Bool}:
  %M.correct(S.Plus{},k,a,b,word_at(k,a,m,left)) : {_ == True{} : Bool}
  I.safe(k,Nat.add(S.rank(k,a),S.rank(k,b)),Nat.add(m,n),small,
    floor(k,a,b,m,n,word_at(k,a,m,left),word_at(k,b,n,right),abs_at(k,a,m,left),abs_at(k,b,n,right)),
    ceiling(k,a,b,m,n,word_at(k,a,m,left),word_at(k,b,n,right),abs_at(k,a,m,left),abs_at(k,b,n,right)))

def sum_at(+k: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: Bound(k,a,m),+right: Bound(k,b,n),
        small: {Z.high(k,Nat.add(m,n)) == False{} : Bool}) -> Bound(k,S.sum(1n+k,a,b),Nat.add(m,n)):
  +t = S.sum(1n+k,a,b)
  +ok = S.safe(S.Plus{},k,a,b)
  eq = M.sound(S.Plus{},k,a,b,word_at(k,a,m,left),word_at(k,b,n,right),
    %Equal.sym(Bool,ok,True{},safe_at(k,a,b,m,n,left,right,small)) : A.Truth(_) Unit{})
  bound(k,t,Nat.add(m,n),U.fits(S.Plus{},1n+k,a,b,word_at(k,a,m,left)),
    I.result(k,t,Nat.add(m,n),Nat.add(S.rank(k,a),S.rank(k,b)),U.fits(S.Plus{},1n+k,a,b,word_at(k,a,m,left)),eq,
      floor(k,a,b,m,n,word_at(k,a,m,left),word_at(k,b,n,right),abs_at(k,a,m,left),abs_at(k,b,n,right)),
      ceiling(k,a,b,m,n,word_at(k,a,m,left),word_at(k,b,n,right),abs_at(k,a,m,left),abs_at(k,b,n,right))))

def safe(+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: Fits(a,m),+right: Fits(b,n),
         small: {Z.high(31n,Nat.add(m,n)) == False{} : Bool}) ->
  {S.safe(S.Plus{},63n,a,b) == True{} : Bool}:
  safe_at(63n,a,b,m,n,left,right,room(32n,31n,63n,Nat.add(m,n),{==},small))

def sum(+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: Fits(a,m),+right: Fits(b,n),
        small: {Z.high(31n,Nat.add(m,n)) == False{} : Bool}) -> Fits(S.sum(64n,a,b),Nat.add(m,n)):
  sum_at(63n,a,b,m,n,left,right,room(32n,31n,63n,Nat.add(m,n),{==},small))

def next(largest: Bool,+a: Nat,+b: Nat) -> Nat:
  Bool.pick(Nat,largest,Q.maximum(a,b),S.sum(64n,a,b))

# The signed maximum returns one operand, so the larger of the two
# magnitude bounds covers either outcome, even for two negative widths.
def maximum(+pick: Bool,+a: Nat,+b: Nat,+m: Nat,+n: Nat,left: Fits(a,m),right: Fits(b,n)) ->
  Fits(Bool.pick(Nat,pick,b,a),S.region_max(m,n)):
  match pick:
    case True{}: grow(b,n,S.region_max(m,n),right,J.maxRight(m,n))
    case False{}: grow(a,m,S.region_max(m,n),left,J.maxLeft(m,n))

def combine(+largest: Bool,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+left: Fits(a,m),+right: Fits(b,n),
            small: {Z.high(31n,S.region_join(largest,m,n)) == False{} : Bool}) ->
  Fits(next(largest,a,b),S.region_join(largest,m,n)):
  match largest:
    case True{}: maximum(Cmp.is_gt(Z.compare(b,a)),a,b,m,n,left,right)
    case False{}: sum(a,b,m,n,left,right,small)

def step_by(+largest: Bool,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+ys: List<&2,List<&2,Nat>>,
            left: Fits(a,m),right: Fits(b,n),small: {Z.high(31n,S.region_join(largest,m,n)) == False{} : Bool}) ->
  {Bool.pick(W.Reply,largest,W.Width{Q.maximum(a,b),ys},
    Q.add(S.calculate(S.Plus{},False{},S.Exact{},S.word(a),S.word(b)),ys)) == W.Width{next(largest,a,b),ys} : W.Reply}:
  match largest:
    case True{}: {==}
    case False{}:
      +w = S.sum(64n,a,b)
      %Equal.sym(Bool,S.safe(S.Plus{},63n,a,b),True{},safe(a,b,m,n,left,right,small)) :
        {Q.add(S.checked(_,w),ys) == W.Width{w,ys} : W.Reply}
      {==}

def step(+mode: Nat,+a: Nat,+b: Nat,+m: Nat,+n: Nat,+ys: List<&2,List<&2,Nat>>,
         left: Fits(a,m),right: Fits(b,n),small: {Z.high(31n,S.region_join(Nat.is_eq(mode,2n),m,n)) == False{} : Bool}) ->
  {Q.combine(S.Exact{},mode,a,W.Width{b,ys}) == W.Width{next(Nat.is_eq(mode,2n),a,b),ys} : W.Reply}:
  step_by(Nat.is_eq(mode,2n),a,b,m,n,ys,left,right,small)
