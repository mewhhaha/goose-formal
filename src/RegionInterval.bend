import Base
import ./Bounds.bend as A
import ./FloatFold.bend as F
import ./Grid.bend as G
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMath.bend as M
import ./SignedOrder.bend as O
import ./Slices.bend as L
import ./Threshold.bend as T

# Work with signed ranks u = 2^k + value. A magnitude budget m
# gives both 2^k <= u+m and u <= 2^k+m without truncated subtraction.
def unpad(+k: Nat,+x: Nat,+y: Nat,eq: {Nat.add(k,x) == Nat.add(k,y) : Nat}) -> {x == y : Nat}:
  %L.cancel(k,x) : {_ == y : Nat}
  %L.cancel(k,y) : {Nat.sub(Nat.add(k,x),k) == _ : Nat}
  %eq : {Nat.sub(Nat.add(k,x),k) == Nat.sub(_,k) : Nat}
  {==}

def strip(k: Nat,+x: Nat,+y: Nat,p: G.Le(Nat.add(k,x),Nat.add(k,y))) -> G.Le(x,y):
  match k:
    case 0n: p
    case 1n+t: strip(t,x,y,p)

def negative(+k: Nat,+x: Nat,word: Z.Below(x,Z.weight(1n+k)),sign: G.Le(Z.weight(k),x)) ->
  {Nat.add(Nat.sub(x,Z.weight(k)),S.absolute_at(k,True{},x)) == Z.weight(k) : Nat}:
  +h = Z.weight(k)
  +u = Nat.sub(x,h)
  +d = S.absolute_at(k,True{},x)
  unpad(h,Nat.add(u,d),h,
    %G.assoc(h,u,d) : {_ == Nat.add(h,h) : Nat}
    %Equal.sym(Nat,Nat.add(h,u),x,O.restore(x,h,sign)) : {Nat.add(_,d) == Nat.add(h,h) : Nat}
    %Equal.sym(Nat,Nat.add(h,h),Z.weight(1n+k),O.halves(k)) : {Nat.add(x,d) == _ : Nat}
    O.restore(Z.weight(1n+k),x,A.weaken(x,Z.weight(1n+k),word)))

def lower(+k: Nat,+x: Nat,+s: Bool,+m: Nat,word: Z.Below(x,Z.weight(1n+k)),sign: O.Half(s,Z.weight(k),x),
          bound: G.Le(S.absolute_at(k,s,x),m)) ->
  G.Le(Z.weight(k),Nat.add(S.offset(s,Z.weight(k),x),m)):
  match s:
    case False{}:
      +h = Z.weight(k)
      %Equal.sym(Nat,Nat.add(Nat.add(h,x),m),Nat.add(h,Nat.add(x,m)),G.assoc(h,x,m)) : G.Le(h,_)
      A.room(h,1n+h,Nat.add(x,m),R.self(h))
    case True{}:
      +u = Nat.sub(x,Z.weight(k))
      %negative(k,x,word,sign) : G.Le(_,Nat.add(u,m))
      G.left(u,S.absolute_at(k,True{},x),m,bound)

def upper(+k: Nat,+x: Nat,+s: Bool,+m: Nat,word: Z.Below(x,Z.weight(1n+k)),sign: O.Half(s,Z.weight(k),x),
          bound: G.Le(S.absolute_at(k,s,x),m)) ->
  G.Le(S.offset(s,Z.weight(k),x),Nat.add(Z.weight(k),m)):
  match s:
    case False{}: G.left(Z.weight(k),x,m,bound)
    case True{}:
      +h = Z.weight(k)
      +u = Nat.sub(x,h)
      A.room(u,1n+h,m,A.weaken(u,h,O.negative(k,x,word,sign)))

def absolute(+k: Nat,+x: Nat,+s: Bool,+m: Nat,word: Z.Below(x,Z.weight(1n+k)),sign: O.Half(s,Z.weight(k),x),
             lo: G.Le(Z.weight(k),Nat.add(S.offset(s,Z.weight(k),x),m)),
             hi: G.Le(S.offset(s,Z.weight(k),x),Nat.add(Z.weight(k),m))) ->
  G.Le(S.absolute_at(k,s,x),m):
  match s:
    case False{}: strip(Z.weight(k),x,m,hi)
    case True{}:
      +u = Nat.sub(x,Z.weight(k))
      strip(u,S.absolute_at(k,True{},x),m,
        %Equal.sym(Nat,Nat.add(u,S.absolute_at(k,True{},x)),Z.weight(k),negative(k,x,word,sign)) : G.Le(_,Nat.add(u,m))
        lo)

def exchange(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,c),Nat.add(b,d)),Nat.add(a,Nat.add(c,Nat.add(b,d))),G.assoc(a,c,Nat.add(b,d))) :
    {Nat.add(Nat.add(a,b),Nat.add(c,d)) == _ : Nat}
  %G.rotate(b,c,d) : {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(a,_) : Nat}
  G.assoc(a,b,Nat.add(c,d))

def floor(+h: Nat,+u: Nat,+v: Nat,+m: Nat,+n: Nat,a: G.Le(h,Nat.add(u,m)),b: G.Le(h,Nat.add(v,n))) ->
  G.Le(Nat.add(h,h),Nat.add(Nat.add(u,v),Nat.add(m,n))):
  %exchange(u,m,v,n) : G.Le(Nat.add(h,h),_)
  G.total(h,h,Nat.add(u,m),Nat.add(v,n),a,b)

def ceiling(+h: Nat,+u: Nat,+v: Nat,+m: Nat,+n: Nat,a: G.Le(u,Nat.add(h,m)),b: G.Le(v,Nat.add(h,n))) ->
  G.Le(Nat.add(u,v),Nat.add(Nat.add(h,h),Nat.add(m,n))):
  %exchange(h,m,h,n) : G.Le(Nat.add(u,v),_)
  G.total(u,v,Nat.add(h,m),Nat.add(h,n),a,b)

def safe_low(+h: Nat,+s: Nat,+m: Nat,small: Z.Below(m,h),lo: G.Le(Nat.add(h,h),Nat.add(s,m))) ->
  G.Le(h,s):
  strip(h,h,s,%A.swap(s,h) : G.Le(Nat.add(h,h),_)
    G.chain(Nat.add(h,h),Nat.add(s,m),Nat.add(s,h),lo,G.left(s,m,h,A.weaken(m,h,small))))

def safe_high(+k: Nat,+s: Nat,+m: Nat,small: Z.Below(m,Z.weight(k)),
              hi: G.Le(s,Nat.add(Nat.add(Z.weight(k),Z.weight(k)),m))) ->
  Z.Below(s,Nat.add(Z.weight(k),Z.weight(1n+k))):
  +h = Z.weight(k)
  +d = Nat.add(h,h)
  %O.halves(k) : Z.Below(s,Nat.add(h,_))
  %A.swap(d,h) : Z.Below(s,_)
  F.strict(s,Nat.add(d,m),Nat.add(d,h),hi,A.offset_below(d,m,h,small))

def safe(+k: Nat,+s: Nat,+m: Nat,+small: {Z.high(k,m) == False{} : Bool},
         lo: G.Le(Nat.add(Z.weight(k),Z.weight(k)),Nat.add(s,m)),
         hi: G.Le(s,Nat.add(Nat.add(Z.weight(k),Z.weight(k)),m))) ->
  {S.representable(k,s,Z.weight(k)) == True{} : Bool}:
  +h = Z.weight(k)
  +upper = Nat.add(h,Z.weight(1n+k))
  T.both(Nat.is_le(h,s),Nat.is_lt(s,upper),
    T.le(h,s,safe_low(h,s,m,%small : O.Half(_,h,m) O.sign(k,m),lo)),
    R.smaller(s,upper,safe_high(k,s,m,%small : O.Half(_,h,m) O.sign(k,m),hi)))

# The signed arithmetic theorem gives h + rank(result) = u + v.
# Cancel one copy of h to recover both bounds on the resulting rank.
def result(+k: Nat,+x: Nat,+m: Nat,+s: Nat,word: Z.Below(x,Z.weight(1n+k)),
           +eq: {Nat.add(Z.weight(k),S.rank(k,x)) == s : Nat},
           lo: G.Le(Nat.add(Z.weight(k),Z.weight(k)),Nat.add(s,m)),
           hi: G.Le(s,Nat.add(Nat.add(Z.weight(k),Z.weight(k)),m))) ->
  G.Le(S.absolute_at(k,Z.high(k,x),x),m):
  +h = Z.weight(k)
  +u = S.rank(k,x)
  absolute(k,x,Z.high(k,x),m,word,O.sign(k,x),
    strip(h,h,Nat.add(u,m),%G.assoc(h,u,m) : G.Le(Nat.add(h,h),_)
      %Equal.sym(Nat,Nat.add(h,u),s,eq) : G.Le(Nat.add(h,h),Nat.add(_,m)) lo),
    strip(h,u,Nat.add(h,m),%G.assoc(h,h,m) : G.Le(Nat.add(h,u),_)
      %Equal.sym(Nat,Nat.add(h,u),s,eq) : G.Le(_,Nat.add(Nat.add(h,h),m)) hi))
