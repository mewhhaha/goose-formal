import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./FloatFold.bend as F
import ./Grid.bend as G
import ./GridBounds.bend as H
import ./Rounding.bend as R

# Finite fields of a nonnegative IEEE interchange encoding. The sign
# travels separately. Value = sig(w,x) * 2^(power(x) - (bias+w)).
type Fields is Data:
  Raw{exponent: Nat, fraction: Nat}

def field(x: Fields) -> Nat:
  match x:
    case Raw{_,f}: f

def exp(x: Fields) -> Nat:
  match x:
    case Raw{e,_}: e

def power(x: Fields) -> Nat:
  H.effective(exp(x))

def sig(w: Nat,x: Fields) -> Nat:
  match x:
    case Raw{e,f}: H.significand(w,e,f)

def rank(+w: Nat,+x: Fields) -> Nat:
  Nat.add(Nat.mul(exp(x),Z.weight(w)),field(x))

def fraction_fits(+w: Nat,+x: Fields) -> Type:
  Z.Below(field(x),Z.weight(w))

def grows(+w: Nat,+x: Fields,+extra: Nat,p: fraction_fits(w,x)) ->
    G.Le(H.four(sig(w,x)),H.unit(w,extra)):
  match x:
    case Raw{e,f}: H.bound(w,e,f,extra,p)

# Both operands use the same format as the target. An exact quotient
# in target units is (sig(a)/sig(b))*2^(power(a)+bias+w-power(b)-power(t)).
def numerator(+w: Nat,+bias: Nat,+a: Fields,+b: Fields,+t: Fields) -> Nat:
  H.scaled(Nat.add(power(a),Nat.add(bias,w)),Nat.add(power(b),power(t)),sig(w,a))

def denominator(+w: Nat,+bias: Nat,+a: Fields,+b: Fields,+t: Fields) -> Nat:
  H.scaled(Nat.add(power(b),power(t)),Nat.add(power(a),Nat.add(bias,w)),sig(w,b))

def input(+w: Nat,+bias: Nat,+a: Fields,+b: Fields,+t: Fields,+extra: Nat) -> Nat:
  H.Exact(numerator(w,bias,a,b,t),H.unit(w,extra))

def center(+w: Nat,+bias: Nat,+a: Fields,+b: Fields,+t: Fields,+extra: Nat) -> Nat:
  H.Half(sig(w,t),denominator(w,bias,a,b,t),H.unit(w,extra))

def rounded(+w: Nat,+bias: Nat,+a: Fields,+b: Fields,+t: Fields,+y: Nat) -> Nat:
  Nat.mul(y,denominator(w,bias,a,b,t))

# The only first-round accuracy hypothesis is strictly less than one
# unit on its own grid. This follows, for example, from a half-ulp bound.
def Accuracy(+w: Nat,+bias: Nat,+a: Fields,+b: Fields,+t: Fields,+extra: Nat,+y: Nat) -> Type:
  H.Fine(numerator(w,bias,a,b,t),denominator(w,bias,a,b,t),H.unit(w,extra),y)

def decision(+w: Nat,+bias: Nat,+a: Fields,+b: Fields,+t: Fields,+extra: Nat,+y: Nat,+odd: Bool,
             dividend: fraction_fits(w,a), divisor: fraction_fits(w,b),
             near: Accuracy(w,bias,a,b,t,extra,y)) ->
    G.Choice(input(w,bias,a,b,t,extra),rounded(w,bias,a,b,t,y),center(w,bias,a,b,t,extra),odd):
  +k = H.unit(w,extra)
  H.divide(Nat.add(power(a),Nat.add(bias,w)),Nat.add(power(b),power(t)),
    sig(w,a),sig(w,b),sig(w,t),k,y,odd,grows(w,a,extra,dividend),
    H.above(sig(w,b),k,grows(w,b,extra,divisor)),H.space(w,extra),near)

def install(+zero: Bool,+q: F.Float,+limit: Nat,+rank: Nat,+odd: Bool,+x: Nat,+y: Nat,+mid: Nat,
            same: G.Choice(x,y,mid,odd)) ->
    {F.store(F.guard(zero,q,limit),q,True{},rank,R.nearest(y,mid,odd)) ==
     F.store(F.eligible(zero,q,limit),q,True{},rank,R.nearest(x,mid,odd)) : F.Outcome}:
  %F.gate(zero,q,limit) :
    {F.store(F.guard(zero,q,limit),q,True{},rank,R.nearest(y,mid,odd)) ==
     F.store(_,q,True{},rank,R.nearest(x,mid,odd)) : F.Outcome}
  %same :
    {F.store(F.guard(zero,q,limit),q,True{},rank,R.nearest(y,mid,odd)) ==
     F.store(F.guard(zero,q,limit),q,True{},rank,_) : F.Outcome}
  {==}

# A spacing ratio of 2*unit(w,extra) follows from this equality on
# the exponents. The equality is a checkable side condition. All
# exponents and fraction fields are unsigned and split before entry.
def Alignment(+w: Nat,+bias: Nat,+wide: Nat,+wide_bias: Nat,+t: Fields,+y: Fields,+extra: Nat) -> Type:
  {Nat.add(power(t),Nat.add(wide_bias,wide)) ==
   Nat.add(power(y),Nat.add(Nat.add(bias,w),Nat.add(4n+w,extra))) : Nat}

def side(+zero: Bool,+sign: Bool,+payload: Nat,+limit: Nat,+index: Nat,+odd: Bool,+x: Nat,+mid: Nat) ->
    F.Outcome:
  F.store(F.guard(zero,F.Finite{sign,payload},limit),F.Finite{sign,payload},True{},index,R.nearest(x,mid,odd))

def direct(+zero: Bool,+sign: Bool,+payload: Nat,+limit: Nat,+index: Nat,+odd: Bool,+x: Nat,+mid: Nat) ->
    F.Outcome:
  F.store(F.eligible(zero,F.Finite{sign,payload},limit),F.Finite{sign,payload},True{},index,R.nearest(x,mid,odd))

def Agreement(+w: Nat,+bias: Nat,+wide: Nat,+wide_bias: Nat) -> Type:
  @+a: Fields -> @+b: Fields -> @+t: Fields -> @+y: Fields ->
  @+extra: Nat -> @+zero: Bool -> @+sign: Bool -> @+limit: Nat ->
  fraction_fits(w,a) -> fraction_fits(w,b) -> Alignment(w,bias,wide,wide_bias,t,y,extra) ->
  Accuracy(w,bias,a,b,t,extra,sig(wide,y)) ->
  {side(zero,sign,rank(wide,y),limit,rank(w,t),B.odd(field(t)),rounded(w,bias,a,b,t,sig(wide,y)),
        center(w,bias,a,b,t,extra)) ==
   direct(zero,sign,rank(wide,y),limit,rank(w,t),B.odd(field(t)),input(w,bias,a,b,t,extra),
          center(w,bias,a,b,t,extra)) : F.Outcome}

def prove(+w: Nat,+bias: Nat,+wide: Nat,+wide_bias: Nat) -> Agreement(w,bias,wide,wide_bias):
  +a => +b => +t => +y => +extra => +zero => +sign => +limit => lhs => rhs => align => near =>
    install(zero,F.Finite{sign,rank(wide,y)},limit,rank(w,t),B.odd(field(t)),
      input(w,bias,a,b,t,extra),rounded(w,bias,a,b,t,sig(wide,y)),center(w,bias,a,b,t,extra),
      decision(w,bias,a,b,t,extra,sig(wide,y),B.odd(field(t)),lhs,rhs,near))

def narrow() -> Agreement(23n,127n,52n,1023n):
  prove(23n,127n,52n,1023n)

# For very large quotients the binary64 grid may already be coarser
# than a target step. In the last target binade, reaching the next
# power of two suffices on each side. Its successor encoding is infinity.
def last(+r: Nat,+d: Nat) ->
    {Nat.add(d,Nat.mul(1n+G.pair(r),d)) == G.pair(Nat.mul(1n+r,d)) : Nat}:
  +p = Nat.mul(r,d)
  %Equal.sym(Nat,Nat.add(Nat.add(d,p),Nat.add(d,p)),Nat.add(d,Nat.add(p,Nat.add(d,p))),
      G.assoc(d,p,Nat.add(d,p))) :
    {Nat.add(d,Nat.mul(1n+G.pair(r),d)) == _ : Nat}
  %G.rotate(d,p,p) :
    {Nat.add(d,Nat.mul(1n+G.pair(r),d)) == Nat.add(d,_) : Nat}
  %G.distribute(r,r,d) :
    {Nat.add(d,Nat.mul(1n+G.pair(r),d)) == Nat.add(d,Nat.add(d,_)) : Nat}
  {==}

def large(+n: Nat,+d: Nat,+r: Nat,+odd: Bool, positive: Z.Below(0n,d),
          beyond: G.Le(Nat.mul(1n+r,d),n)) ->
    {R.nearest(G.pair(n),Nat.mul(1n+G.pair(r),d),odd) == True{} : Bool}:
  +mid = Nat.mul(1n+G.pair(r),d)
  step = G.right(mid,1n,d,positive)
  upper = H.doubled(Nat.mul(1n+r,d),n,beyond)
  F.above(G.pair(n),mid,odd,G.chain(1n+mid,Nat.add(d,mid),G.pair(n),step,
    %Equal.sym(Nat,Nat.add(d,mid),G.pair(Nat.mul(1n+r,d)),last(r,d)) :
      G.Le(_,G.pair(n))
    upper))

def capped(+n: Nat,+d: Nat,+r: Nat,+odd: Bool,+zero: Bool,+q: F.Float,+limit: Nat,+index: Nat,
           positive: Z.Below(0n,d), beyond: G.Le(Nat.mul(1n+r,d),n)) ->
    {F.store(F.guard(zero,q,limit),q,True{},index,
             R.nearest(G.pair(n),Nat.mul(1n+G.pair(r),d),odd)) ==
     F.store(F.eligible(zero,q,limit),q,True{},index,True{}) : F.Outcome}:
  %F.gate(zero,q,limit) :
    {F.store(F.guard(zero,q,limit),q,True{},index,R.nearest(G.pair(n),Nat.mul(1n+G.pair(r),d),odd)) ==
     F.store(_,q,True{},index,True{}) : F.Outcome}
  %large(n,d,r,odd,positive,beyond) :
    {F.store(F.guard(zero,q,limit),q,True{},index,R.nearest(G.pair(n),Nat.mul(1n+G.pair(r),d),odd)) ==
     F.store(F.guard(zero,q,limit),q,True{},index,_) : F.Outcome}
  {==}

def Overflow() -> Type:
  @+n: Nat -> @+d: Nat -> @+r: Nat -> @+odd: Bool -> @+zero: Bool -> @+q: F.Float ->
  @+limit: Nat -> @+index: Nat -> Z.Below(0n,d) -> G.Le(Nat.mul(1n+r,d),n) ->
  {F.store(F.guard(zero,q,limit),q,True{},index,R.nearest(G.pair(n),Nat.mul(1n+G.pair(r),d),odd)) ==
   F.store(F.eligible(zero,q,limit),q,True{},index,True{}) : F.Outcome}

def Bridge() -> Type:
  Agreement(23n,127n,52n,1023n) & Overflow()

def certify() -> Bridge():
  (narrow(),+n => +d => +r => +odd => +zero => +q => +limit => +index => p => b =>
      capped(n,d,r,odd,zero,q,limit,index,p,b))
