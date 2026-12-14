import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as R
import ./Arithmetic.bend as D

# Moving zero to the midpoint puts signed words in natural order.
# The same change of coordinates adds half a period modulo the width.
def double(n: Nat) -> {Nat.add(n,n) == Z.twice(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      +i = i
      %Equal.sym(Nat,Nat.add(i,1n+i),1n+Nat.add(i,i),A.right_succ(i,i)) :
        {1n+_ == 2n+Z.twice(i) : Nat}
      %double(i) : {2n+Nat.add(i,i) == 2n+_ : Nat}
      {==}

def halves(+k: Nat) ->
  {Nat.add(Z.weight(k),Z.weight(k)) == Z.weight(1n+k) : Nat}:
  double(Z.weight(k))

def strip(pad: Nat, a: Nat, b: Nat, fit: Z.Below(Nat.add(pad,a),Nat.add(pad,b))) ->
  Z.Below(a,b):
  match pad:
    case 0n:
      fit
    case 1n+i:
      strip(i,a,b,fit)

def restore(+a: Nat, +b: Nat, p: Z.Below(b,1n+a)) ->
  {Nat.add(b,Nat.sub(a,b)) == a : Nat}:
  %A.swap(Nat.sub(a,b),b) : {_ == a : Nat}
  D.restore(a,b,p)

def remove(+pad: Nat, +a: Nat, +b: Nat, fits: Z.Below(a,Nat.add(pad,b)), p: Z.Below(pad,1n+a)) ->
  Z.Below(Nat.sub(a,pad),b):
  strip(pad,Nat.sub(a,pad),b,
    %Equal.sym(Nat,Nat.add(pad,Nat.sub(a,pad)),a,restore(a,pad,p)) :
      Z.Below(_,Nat.add(pad,b))
    fits)

def Half(sign: Bool, h: Nat, x: Nat) -> Type:
  match sign:
    case True{}:
      Z.Below(h,1n+x)
    case False{}:
      Z.Below(x,h)

def advance(s: Bool, h: Nat, x: Nat, p: Half(s,h,x)) -> Half(s,1n+h,1n+x):
  match s:
    case True{}:
      p
    case False{}:
      p

def classify(x: Nat, h: Nat) -> Half(Nat.is_ge(x,h),h,x):
  match x h:
    case 0n 0n:
      Unit{}
    case 0n 1n+j:
      Unit{}
    case 1n+i 0n:
      Unit{}
    case 1n+i 1n+j:
      +i = i
      +j = j
      advance(Nat.is_ge(i,j),j,i,classify(i,j))

def sign(+k: Nat, +x: Nat) -> Half(Z.high(k,x),Z.weight(k),x):
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,Z.weight(k)),Z.sign_threshold(k,x)) :
    Half(_,Z.weight(k),x)
  classify(x,Z.weight(k))

def negative(+k: Nat, +x: Nat, valid: Z.Below(x,Z.weight(1n+k)), p: Z.Below(Z.weight(k),1n+x)) ->
  Z.Below(Nat.sub(x,Z.weight(k)),Z.weight(k)):
  +h = Z.weight(k)
  remove(h,x,h,
    %Equal.sym(Nat,Nat.add(h,h),Z.weight(1n+k),halves(k)) : Z.Below(x,_)
    valid, p)

def bounded(s: Bool, +k: Nat, +x: Nat, valid: Z.Below(x,Z.weight(1n+k)), p: Half(s,Z.weight(k),x)) ->
  Z.Below(S.offset(s,Z.weight(k),x),Z.weight(1n+k)):
  match s:
    case True{}:
      +h = Z.weight(k)
      %halves(k) : Z.Below(Nat.sub(x,h),_)
      A.room(Nat.sub(x,h),h,h,negative(k,x,valid,p))
    case False{}:
      +h = Z.weight(k)
      %halves(k) : Z.Below(Nat.add(h,x),_)
      A.offset_below(h,x,h,p)

law fits:
  for +k: Nat
  for +x: Nat
  for valid: Z.Below(x,Z.weight(1n+k))
  Z.Below(S.rank(k,x),Z.weight(1n+k))

def fits(k,x,valid):
  bounded(Z.high(k,x),k,x,valid,sign(k,x))

def rotated(s: Bool, +k: Nat, +x: Nat, p: Half(s,Z.weight(k),x)) ->
  R.Cong(Z.mask(1n+k),S.offset(s,Z.weight(k),x),Nat.add(Z.weight(k),x)):
  match s:
    case False{}:
      {==}
    case True{}:
      +h = Z.weight(k)
      +m = Z.mask(1n+k)
      +y = Nat.sub(x,h)
      %restore(x,h,p) : R.Cong(m,y,Nat.add(h,_))
      %B.associate(h,h,y) : R.Cong(m,y,_)
      %Equal.sym(Nat,Nat.add(h,h),1n+m,halves(k)) : R.Cong(m,y,Nat.add(_,y))
      R.flip(m,Nat.add(1n+m,y),y,R.add_period(m,y))

law residue:
  for +k: Nat
  for +x: Nat
  R.Cong(Z.mask(1n+k),S.rank(k,x),Nat.add(Z.weight(k),x))

def residue(k,x):
  rotated(Z.high(k,x),k,x,sign(k,x))

def translate(t: Nat, x: Nat, y: Nat) ->
  {Nat.cmp(Nat.add(t,x),Nat.add(t,y)) == Nat.cmp(x,y) : Cmp}:
  match t:
    case 0n:
      {==}
    case 1n+i:
      translate(i,x,y)

def less(x: Nat, y: Nat, p: Z.Below(x,y)) -> {Nat.cmp(x,y) == LT{} : Cmp}:
  match x y:
    case 0n 0n:
      match p:
    case 1n+i 0n:
      match p:
    case 0n 1n+j:
      {==}
    case 1n+i 1n+j:
      less(i,j,p)

def greater(x: Nat, y: Nat, p: Z.Below(y,x)) -> {Nat.cmp(x,y) == GT{} : Cmp}:
  match x y:
    case 0n 0n:
      match p:
    case 0n 1n+j:
      match p:
    case 1n+i 0n:
      {==}
    case 1n+i 1n+j:
      greater(i,j,p)

def compare(s: Bool, t: Bool, +k: Nat, +x: Nat, +y: Nat,
            vx: Z.Below(x,Z.weight(1n+k)), vy: Z.Below(y,Z.weight(1n+k)),
            px: Half(s,Z.weight(k),x), py: Half(t,Z.weight(k),y)) ->
  {Nat.cmp(S.offset(s,Z.weight(k),x),S.offset(t,Z.weight(k),y)) == Z.order(s,t,x,y) : Cmp}:
  match s t:
    case True{} True{}:
      +h = Z.weight(k)
      +a = Nat.sub(x,h)
      +b = Nat.sub(y,h)
      %restore(x,h,px) : {Nat.cmp(a,b) == Nat.cmp(_,y) : Cmp}
      %restore(y,h,py) : {Nat.cmp(a,b) == Nat.cmp(Nat.add(h,a),_) : Cmp}
      Equal.sym(Cmp,Nat.cmp(Nat.add(h,a),Nat.add(h,b)),Nat.cmp(a,b),translate(h,a,b))
    case True{} False{}:
      +h = Z.weight(k)
      less(Nat.sub(x,h),Nat.add(h,y),A.room(Nat.sub(x,h),h,y,negative(k,x,vx,px)))
    case False{} True{}:
      +h = Z.weight(k)
      greater(Nat.add(h,x),Nat.sub(y,h),A.room(Nat.sub(y,h),h,x,negative(k,y,vy,py)))
    case False{} False{}:
      translate(Z.weight(k),x,y)

def order(+k: Nat, +x: Nat, +y: Nat) -> Cmp:
  Z.order(Z.high(k,x),Z.high(k,y),x,y)

law ordered:
  for +k: Nat
  for +x: Nat
  for +y: Nat
  for vx: Z.Below(x,Z.weight(1n+k))
  for vy: Z.Below(y,Z.weight(1n+k))
  {Nat.cmp(S.rank(k,x),S.rank(k,y)) == order(k,x,y) : Cmp}

def ordered(k,x,y,vx,vy):
  compare(Z.high(k,x),Z.high(k,y),k,x,y,vx,vy,sign(k,x),sign(k,y))
