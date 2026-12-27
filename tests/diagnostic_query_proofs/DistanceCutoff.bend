import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./SignedMath.bend as M
import ./Positive.bend as P
import ./Threshold.bend as T
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./DistanceIndex.bend as I

# A checked increment of a negative i64 cannot overflow. The rank of
# this value is below half the modulus. The rank of +1 is half plus one.
def ranks(+k: Nat,+x: Nat,fit: Z.Below(x,Z.weight(k)),one: Z.Below(1n,Z.weight(k))) ->
  {S.test(S.Plus{},k,x,Nat.add(Z.weight(k),1n)) == True{} : Bool}:
  +h = Z.weight(k)
  +u = Nat.add(h,1n)
  +m = Z.weight(1n+k)
  %A.swap(u,x) : {S.representable(k,_,h) == True{} : Bool}
  T.both(Nat.is_le(h,Nat.add(u,x)),Nat.is_lt(Nat.add(u,x),Nat.add(h,m)),
    %Equal.sym(Nat,Nat.add(u,x),Nat.add(h,1n+x),B.associate(h,1n,x)) :
      {Nat.is_le(h,_) == True{} : Bool}
    M.weak(h,1n+x),
    T.ceiling(m,u,x,h,%O.halves(k) : Z.Below(u,_) A.offset_below(h,1n,h,one),A.weaken(x,h,fit)))

def low(+k: Nat,+x: Nat,+negative: {Z.high(k,x) == True{} : Bool},valid: Z.Below(x,Z.weight(1n+k))) ->
  Z.Below(S.rank(k,x),Z.weight(k)):
  %Equal.sym(Bool,Z.high(k,x),True{},negative) : Z.Below(S.offset(_,Z.weight(k),x),Z.weight(k))
  O.negative(k,x,valid,%negative : O.Half(_,Z.weight(k),x) O.sign(k,x))

def negative(+k: Nat,+x: Nat,sign: {Z.high(k,x) == True{} : Bool},
             valid: Z.Below(x,Z.weight(1n+k)) & Z.Below(x,Z.weight(1n+k)),
             positive: Z.Below(1n,Z.weight(k)) & Z.Below(1n,Z.weight(k))) ->
  {S.safe(S.Plus{},k,x,1n) == True{} : Bool}:
  (p,q) = valid
  (a,b) = positive
  %M.correct(S.Plus{},k,x,1n,p) : {_ == True{} : Bool}
  %Equal.sym(Nat,S.rank(k,1n),Nat.add(Z.weight(k),1n),P.rank(k,1n,a)) :
    {S.test(S.Plus{},k,S.rank(k,x),_) == True{} : Bool}
  ranks(k,S.rank(k,x),low(k,x,sign,q),b)

# If the limit is nonnegative, the taken branch gives a tighter bound
# than the word-size guard. It is below the compared value, at most 64.
def below(+x: Nat,+limit: Nat,small: {Nat.is_lt(x,65n) == True{} : Bool},
          sign: {Z.high(63n,limit) == False{} : Bool},gt: {Cmp.is_gt(Z.compare(x,limit)) == True{} : Bool}) ->
  {Nat.is_lt(limit,x) == True{} : Bool}:
  %E.flipped(limit,x) : {_ == True{} : Bool}
  %sign : {Cmp.is_gt(Z.order(False{},_,x,limit)) == True{} : Bool}
  %I.high(x,I.widen(x,65n,131n,small,{==})) : {Cmp.is_gt(Z.order(_,Z.high(63n,limit),x,limit)) == True{} : Bool}
  gt

def fitted(+v:Nat,+k:Nat,+limit:Nat,eq:{v == B.low(k,limit) : Nat}) -> Z.Below(v,Z.weight(k)):
  %Equal.sym(Nat,v,B.low(k,limit),eq) : Z.Below(_,Z.weight(k))
  B.low_fits(k,limit)

def down(+k:Nat,+v:Nat,sign:{Z.high(1n+k,v) == True{} : Bool},
         fits: Z.Below(v,Z.weight(2n+k)) & Z.Below(v,Z.weight(2n+k))) ->
  {S.safe(S.Plus{},1n+k,v,1n) == True{} : Bool}:
  negative(1n+k,v,sign,fits,(Unit{},Unit{}))

def up(+k:Nat,+v:Nat,fit: Z.Below(Nat.add(v,1n), Z.weight(k))) ->
  {S.safe(S.Plus{},k,v,1n) == True{} : Bool}:
  P.safe(k,v,1n,fit)

def in_range(+v: Nat,+x: Nat,s: Bool,sign: {Z.high(63n,v) == s : Bool},
             +small: {Nat.is_lt(x,65n) == True{} : Bool},gt: {Cmp.is_gt(Z.compare(x,v)) == True{} : Bool},
             fits: Z.Below(v,Z.weight(64n)) & Z.Below(v,Z.weight(64n))) ->
  {S.safe(S.Plus{},63n,v,1n) == True{} : Bool}:
  match s:
    case True{}:
      down(62n,v,sign,fits)
    case False{}:
      +fit = I.less(v,x,65n,below(x,v,small,sign,gt),small)
      up(63n,v,I.word(Nat.add(v,1n),
        %Equal.sym(Nat,Nat.add(v,1n),1n+v,A.swap(v,1n)) : {Nat.is_lt(_,131n) == True{} : Bool}
        I.widen(v,65n,130n,fit,{==})))

def safe(+x: Nat,+limit: Nat,s: Bool,sign: {Z.high(63n,S.bits64(limit)) == s : Bool},
         +small: {Nat.is_lt(x,65n) == True{} : Bool},gt: {Cmp.is_gt(Z.compare(x,S.bits64(limit))) == True{} : Bool}) ->
  {S.safe(S.Plus{},63n,S.bits64(limit),1n) == True{} : Bool}:
  in_range(S.bits64(limit),x,s,sign,small,gt,(fitted(S.bits64(limit),64n,limit,{==}),fitted(S.bits64(limit),64n,limit,{==})))

def increment(limit: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word64(limit),S.word(1n))

def check(x: Nat,+limit: Nat,rest: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGt{},S.Exact{},S.word(x),S.word64(limit)),increment(limit),rest)
