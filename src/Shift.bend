import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Mask.bend as M
import ./Residue.bend as R
import ./Signed.bend as Z
import ./Arithmetic.bend as J
import ./Semantics.bend as S

# Taking the low k bits computes reduction modulo 2^k. Prove this
# independently of any host shift or division implementation.
def restore(+n: Nat, +x: Nat) ->
  {B.join(n,B.low(n,x),B.high(n,x)) == x : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +lo = B.low(k,B.half(x))
      +hi = B.shift(k,B.high(k,B.half(x)))
      +b = B.odd(x)
      %B.low_step(k,x) : {Nat.add(_,Z.twice(hi)) == x : Nat}
      %Equal.sym(Nat,Nat.add(B.push(b,lo),Z.twice(hi)),B.push(b,Nat.add(lo,hi)),B.push_add(b,lo,hi)) :
        {_ == x : Nat}
      %Equal.sym(Nat,Nat.add(lo,hi),B.half(x),restore(k,B.half(x))) : {B.push(b,_) == x : Nat}
      B.unwind(x)

def periods(+n: Nat, +x: Nat) -> R.Cong(Z.mask(n),B.shift(n,x),0n):
  match x:
    case 0n: R.lift(Z.mask(n),B.shift(n,0n),0n,C.empty(n))
    case 1n+ +i:
      +m = Z.mask(n)
      +t = B.shift(n,i)
      %Equal.sym(Nat,B.shift(n,1n+i),Nat.add(B.shift(n,1n),t),B.shift_sum(n,1n,i)) :
        R.Cong(m,_,0n)
      %Equal.sym(Nat,B.shift(n,1n),Z.weight(n),B.unit_weight(n)) :
        R.Cong(m,Nat.add(_,t),0n)
      R.join(m,Nat.add(1n+m,t),t,0n,R.add_period(m,t),periods(n,i))

law low:
  for +n: Nat
  for +x: Nat
  {Nat.mod(x,Z.weight(n)) == B.low(n,x) : Nat}

def low(n,x):
  +n = n
  +x = x
  +m = Z.mask(n)
  +lo = B.low(n,x)
  +hi = B.high(n,x)
  %restore(n,x) : {Nat.mod(_,Z.weight(n)) == lo : Nat}
  %R.exact(m,lo,B.low_fits(n,x)) : {Nat.mod(B.join(n,lo,hi),Z.weight(n)) == _ : Nat}
  %A.right_zero(lo) : R.Cong(m,B.join(n,lo,hi),_)
  R.left(m,lo,B.shift(n,hi),0n,periods(n,hi))

# Reducing the shift count and then the result implements a modular
# left shift. The instantiations use 2^bits = width.
def masked_left(+width: Nat, +bits: Nat, +x: Nat, +n: Nat) ->
  {B.low(width,B.shift(B.low(bits,n),x)) ==
   Nat.mod(B.shift(Nat.mod(n,Z.weight(bits)),x),Z.weight(width)) : Nat}:
  %low(bits,n) :
    {B.low(width,B.shift(_,x)) == Nat.mod(B.shift(Nat.mod(n,Z.weight(bits)),x),Z.weight(width)) : Nat}
  +v = B.shift(Nat.mod(n,Z.weight(bits)),x)
  Equal.sym(Nat,Nat.mod(v,Z.weight(width)),B.low(width,v),low(width,v))

# Congruence modulo a machine word survives restricting the comparison
# to the low bits consumed by a shift instruction.
def restrict(+bits: Nat, +extra: Nat, +x: Nat, +y: Nat,
             same: R.Cong(Z.mask(Nat.add(bits,extra)),x,y)) ->
  R.Cong(Z.mask(bits),x,y):
  +slot = Nat.add(bits,extra)
  +width = Z.weight(slot)
  %Equal.sym(Nat,Nat.mod(x,Z.weight(bits)),B.low(bits,x),low(bits,x)) : {_ == Nat.mod(y,Z.weight(bits)) : Nat}
  %Equal.sym(Nat,Nat.mod(y,Z.weight(bits)),B.low(bits,y),low(bits,y)) : {B.low(bits,x) == _ : Nat}
  %M.lower(bits,extra,x) : {_ == B.low(bits,y) : Nat}
  %M.lower(bits,extra,y) : {B.low(bits,B.low(slot,x)) == _ : Nat}
  %low(slot,x) :
    {B.low(bits,_) == B.low(bits,B.low(slot,y)) : Nat}
  %low(slot,y) :
    {B.low(bits,Nat.mod(x,width)) == B.low(bits,_) : Nat}
  %same : {B.low(bits,Nat.mod(x,width)) == B.low(bits,_) : Nat}
  {==}

# The opposite shift of an unsigned rotation uses width - x in a
# finite slot. Even after a borrow its low bits encode the additive
# inverse of x modulo width. In particular both counts can be zero.
def Opposite(+bits: Nat, +extra: Nat, +x: Nat) -> Type:
  +width = Z.weight(bits)
  {B.low(bits,S.difference(Nat.add(bits,extra),width,x)) ==
   Nat.mod(Nat.sub(width,Nat.mod(x,width)),width) : Nat}

def opposite(+bits: Nat, +extra: Nat, +x: Nat,
             fits: Z.Below(x,Z.weight(Nat.add(bits,extra)))) ->
  Opposite(bits,extra,x):
  +m = Z.mask(bits)
  +width = Z.weight(bits)
  +q = Nat.mod(x,width)
  +d = Nat.sub(width,q)
  +slot = Nat.add(bits,extra)
  +wrapped = S.difference(slot,width,x)
  %low(bits,wrapped) : {_ == Nat.mod(d,width) : Nat}
  R.cancel(m,x,wrapped,d,
    R.join(m,Nat.add(x,wrapped),width,Nat.add(x,d),
      restrict(bits,extra,Nat.add(x,wrapped),width,J.borrowed(slot,width,x,fits)),
      R.join(m,width,Nat.add(d,q),Nat.add(x,d),
        R.flip(m,Nat.add(d,q),width,R.lift(m,Nat.add(d,q),width,
          J.restore(width,q,A.weaken(q,width,R.fits(m,x))))),
        R.join(m,Nat.add(d,q),Nat.add(q,d),Nat.add(x,d),
          R.lift(m,Nat.add(d,q),Nat.add(q,d),A.swap(d,q)),
          R.right(m,d,q,x,R.reduce(m,x))))))

# The count can be a signed two's-complement pattern. Reducing the
# count to a machine slot before selecting its low bits is harmless.
law count:
  for +n: Nat
  for +upper: Nat
  for +x: Nat
  {B.masked(Nat.add(n,upper),x,Z.mask(n)) ==
    Nat.mod(B.low(Nat.add(n,upper),x),Z.weight(n)) : Nat}

def count(n,upper,x):
  +n = n
  +upper = upper
  +x = x
  +slot = B.low(Nat.add(n,upper),x)
  %Equal.sym(Nat,B.masked(Nat.add(n,upper),x,Z.mask(n)),B.low(n,x),M.low_mask(n,upper,x)) : {_ == Nat.mod(slot,Z.weight(n)) : Nat}
  %Equal.sym(Nat,Nat.mod(slot,Z.weight(n)),B.low(n,slot),low(n,slot)) : {B.low(n,x) == _ : Nat}
  Equal.sym(Nat,B.low(n,slot),B.low(n,x),M.lower(n,upper,x))

# Left shifts discard the high k bits and fill k zero bits below.
def left(+k: Nat, +n: Nat, +x: Nat) ->
  {B.low(Nat.add(k,n),B.shift(k,x)) == B.shift(k,B.low(n,x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +i:
      +v = B.shift(i,x)
      +w = Nat.add(i,n)
      %Equal.sym(Nat,B.low(1n+w,Z.twice(v)),B.push(False{},B.low(w,v)),M.kept_bit(w,False{},v)) :
        {_ == Z.twice(B.shift(i,B.low(n,x))) : Nat}
      %left(i,n,x) : {Z.twice(B.low(w,v)) == Z.twice(_) : Nat}
      {==}

# Exactly k bits are lost, including when the count selected from the
# runtime operand is zero. Keep a remaining sign bit for signed right.
type Op is Data:
  Left{}
  Logical{}
  Arithmetic{}

def Correct(op: Op, +k: Nat, +n: Nat) -> Type:
  match op:
    case Left{}:
      +width = Nat.add(k,1n+n)
      @+x:Nat -> {Nat.mod(B.shift(k,x),Z.weight(width)) == B.shift(k,B.low(1n+n,x)) : Nat}
    case Logical{}:
      +width = Nat.add(k,1n+n)
      @+x:Nat -> {B.high(k,B.low(width,x)) == B.low(1n+n,B.high(k,x)) : Nat}
    case Arithmetic{}:
      +width = Nat.add(k,1n+n)
      @+s:Bool -> @+x:Nat -> Z.Below(x,Z.weight(Nat.add(k,n))) ->
        {B.fill(Z.high(Nat.add(k,n),C.word(width,s,x)),1n+n,k,B.high(k,C.word(width,s,x))) ==
         C.word(width,s,B.high(k,x)) : Nat}

def correct(+op: Op, +k: Nat, +n: Nat) -> Correct(op,k,n):
  match op:
    case Left{}:
      +x =>
        +width = Nat.add(k,1n+n)
        %Equal.sym(Nat,Nat.mod(B.shift(k,x),Z.weight(width)),B.low(width,B.shift(k,x)),low(width,B.shift(k,x))) :
          {_ == B.shift(k,B.low(1n+n,x)) : Nat}
        left(k,1n+n,x)
    case Logical{}: +x => M.upper(k,1n+n,x)
    case Arithmetic{}: +s => +x => fit => C.shift_by(k,n,s,x,C.twice(x,Z.weight(Nat.add(k,n)),fit))

def partition(+n: Nat, +width: Nat, fit: Z.Below(n,width)) ->
  {Nat.add(n,1n+Nat.sub(width,1n+n)) == width : Nat}:
  match n width:
    case _ 0n:
      match fit:
    case 0n 1n+w:
      match w:
        case 0n: {==}
        case 1n+x: {==}
    case 1n+ +k 1n+ +w:
      %partition(k,w,fit) : {1n+Nat.add(k,1n+Nat.sub(w,1n+k)) == 1n+_ : Nat}
      {==}

def Applied(+op: Op, +k: Nat, +width: Nat) -> Type:
  +n = Nat.sub(width,1n+k)
  {Nat.add(k,1n+n) == width : Nat} & Correct(op,k,n)

def applied(+op: Op, +k: Nat, +width: Nat, fit: Z.Below(k,width)) -> Applied(op,k,width):
  (partition(k,width,fit),correct(op,k,Nat.sub(width,1n+k)))

def Agreement(+op: Op, +bits: Nat, +extra: Nat) -> Type:
  +slot = Nat.add(bits,extra)
  +width = Z.weight(bits)
  @+raw:Nat ->
    {B.masked(slot,raw,Z.mask(bits)) == Nat.mod(B.low(slot,raw),width) : Nat} &
    (Applied(op,Nat.mod(B.low(slot,raw),width),width) & Opposite(bits,extra,B.low(slot,raw)))

law certify:
  for +op: Op
  for +bits: Nat
  for +extra: Nat
  Agreement(op,bits,extra)

def certify(op,bits,extra):
  +bits = bits
  +extra = extra
  +raw =>
    +slot = B.low(Nat.add(bits,extra),raw)
    (count(bits,extra,raw),
      (applied(op,Nat.mod(slot,Z.weight(bits)),Z.weight(bits),R.fits(Z.mask(bits),slot)),
       opposite(bits,extra,slot,B.low_fits(Nat.add(bits,extra),raw))))
