import Base
import ./Semantics.bend as S
import ./Refine.bend as R
import ./Signed.bend as Z
import ./Bits.bend as B

def Truth(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def passed(ok: Bool, value: S.Value, answer: S.Atom,
           success: {S.within(ok, value) == S.Good{answer} : S.Value}) -> Truth(ok):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      %Equal.sym(S.Value, S.Fault{}, S.Good{answer}, success) : R.Defined(_)
      Unit{}

def le_below(n: Nat, size: Nat, sign: Nat,
             in_bounds: Truth(Nat.is_le(n, size)), valid: Z.Below(size, sign)) -> Z.Below(n, sign):
  match n size sign:
    case _ 0n 0n:
      match valid:
    case _ 1n+y 0n:
      match valid:
    case 0n _ 1n+w:
      Unit{}
    case 1n+x 0n 1n+w:
      match in_bounds:
    case 1n+x 1n+y 1n+w:
      le_below(x, y, w, in_bounds, valid)

def weaken(n: Nat, k: Nat, h: Z.Below(n, k)) -> Z.Below(n, 1n+k):
  match n k:
    case 0n _:
      Unit{}
    case 1n+p 0n:
      match h:
    case 1n+p 1n+w:
      weaken(p, w, h)

# Both addends fit whenever the sum fits. For i64 bit patterns this
# rules out either input having a set sign bit on a successful update.
law first_addend:
  for a: Nat
  for b: Nat
  for sign: Nat
  for small: Z.Below(Nat.add(a, b), sign)
  Z.Below(a, sign)

def first_addend(a, b, sign, small):
  match a b sign:
    case 0n 0n 0n:
      match small:
    case 0n 1n+y 0n:
      match small:
    case 0n _ 1n+w:
      Unit{}
    case 1n+x y 0n:
      match small:
    case 1n+x y 1n+w:
      first_addend(x, y, w, small)

law second_addend:
  for a: Nat
  for +b: Nat
  for +sign: Nat
  for small: Z.Below(Nat.add(a, b), sign)
  Z.Below(b, sign)

def second_addend(a, b, sign, small):
  match a sign:
    case 0n s:
      small
    case 1n+x 0n:
      match small:
    case 1n+x 1n+w:
      weaken(b, w, second_addend(x, b, w, small))

law advance_bound:
  for offset: Nat
  for +size: Nat
  for xs: List<&2, Nat>
  for +pos: Nat
  for +amount: Nat
  for sign: Nat
  for v: S.Atom
  for legal: Z.Below(size, sign)
  for success: {S.advance(S.Pair{S.View{offset, size, xs}, S.Word{pos}}, S.Word{amount}) == S.Good{v} : S.Value}
  Z.Below(Nat.add(amount, pos), sign)

def advance_bound(offset, size, xs, pos, amount, sign, v, legal, success):
  +sum = Nat.add(amount, pos)
  next : S.Value = S.Good{S.Pair{S.View{offset, size, xs}, S.Word{sum}}}
  le_below(sum, size, sign, passed(Nat.is_le(sum, size), next, v, success), legal)

def right_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %right_zero(i) : {1n+Nat.add(i, 0n) == 1n+_ : Nat}
      {==}

def right_succ(a: Nat, b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+i:
      %right_succ(i, b) : {1n+Nat.add(i, 1n+b) == 1n+_ : Nat}
      {==}

def swap(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, right_zero(b))
    case 1n+i:
      +i = i
      %Equal.sym(Nat, Nat.add(b, 1n+i), 1n+Nat.add(b, i), right_succ(b, i)) :
        {Nat.add(1n+i, b) == _ : Nat}
      %swap(i, b) : {1n+Nat.add(i, b) == 1n+_ : Nat}
      {==}

# A word of width w + k consists of k additional bits and the original
# w bits. For a negative word all k higher bits are set.
def room(x: Nat, b: Nat, more: Nat, p: Z.Below(x,b)) -> Z.Below(x,Nat.add(b,more)):
  match x b:
    case _ 0n:
      match p:
    case 0n 1n+j:
      Unit{}
    case 1n+i 1n+j:
      room(i,j,more,p)

def offset_below(pad: Nat, x: Nat, b: Nat, p: Z.Below(x,b)) ->
  Z.Below(Nat.add(pad,x),Nat.add(pad,b)):
  match pad:
    case 0n:
      p
    case 1n+i:
      offset_below(i,x,b,p)

def limit(+width: Nat, +extra: Nat) ->
  {Nat.add(Z.weight(width),B.shift(width,Z.mask(extra))) == Z.weight(Nat.add(width,extra)) : Nat}:
  %B.unit_weight(width) :
    {Nat.add(_,B.shift(width,Z.mask(extra))) == Z.weight(Nat.add(width,extra)) : Nat}
  B.negative_power(width,extra)

def filled(+sign: Bool, +width: Nat, +extra: Nat, +x: Nat, p: Z.Below(x,Z.weight(width))) ->
  Z.Below(B.fill(sign,width,extra,x),Z.weight(Nat.add(width,extra))):
  match sign:
    case True{}:
      %limit(width,extra) : Z.Below(B.fill(True{},width,extra,x),_)
      +pad = B.shift(width,Z.mask(extra))
      %swap(pad,Z.weight(width)) : Z.Below(Nat.add(pad,x),_)
      offset_below(pad,x,Z.weight(width),p)
    case False{}:
      %limit(width,extra) : Z.Below(x,_)
      room(x,Z.weight(width),B.shift(width,Z.mask(extra)),p)

law extension_fits:
  for +top: Nat
  for +extra: Nat
  for +x: Nat
  for p: Z.Below(x,Z.weight(1n+top))
  Z.Below(B.extend(top,extra,x),Z.weight(1n+Nat.add(top,extra)))

def extension_fits(top,extra,x,p):
  +top = top
  +x = x
  filled(Z.high(top,x),1n+top,extra,x,p)

def padding(+d: Nat, +x: Nat) -> {Nat.is_ge(Nat.add(Z.twice(d),x),d) == True{} : Bool}:
  match d:
    case 0n:
      match x:
        case 0n:
          {==}
        case 1n+i:
          {==}
    case 1n+k:
      %right_succ(Z.twice(k),x) :
        {Nat.is_ge(_,k) == True{} : Bool}
      padding(k,1n+x)

def copy(sign: Bool, d: Nat, x: Nat) -> Nat:
  match sign:
    case True{}:
      Nat.add(Z.twice(d),x)
    case False{}:
      x

def bump_copy(+sign: Bool, +d: Nat, +x: Nat) ->
  {copy(sign,d,1n+x) == 1n+copy(sign,d,x) : Nat}:
  match sign:
    case True{}:
      right_succ(Z.twice(d),x)
    case False{}:
      {==}

# Raising the sign threshold by d leaves all smaller words below it.
# Larger words gain 2*d, so they remain in the upper half.
def raised(+x: Nat, +b: Nat, +d: Nat) ->
  {Nat.is_ge(copy(Nat.is_ge(x,b),d,x),Nat.add(b,d)) == Nat.is_ge(x,b) : Bool}:
  match x b:
    case 0n 0n:
      padding(d,0n)
    case 1n+i 0n:
      padding(d,1n+i)
    case 0n 1n+j:
      {==}
    case 1n+i 1n+j:
      +q = Nat.is_ge(i,j)
      %Equal.sym(Nat,copy(q,d,1n+i),1n+copy(q,d,i),bump_copy(q,d,i)) :
        {Nat.is_ge(_,1n+Nat.add(j,d)) == q : Bool}
      raised(i,j,d)

def shifted_sign(+sign: Bool, +top: Nat, +extra: Nat, +x: Nat) ->
  {B.fill(sign,1n+top,extra,x) == copy(sign,B.shift(top,Z.mask(extra)),x) : Nat}:
  match sign:
    case True{}:
      {==}
    case False{}:
      {==}

law extension_sign:
  for +top: Nat
  for +extra: Nat
  for +x: Nat
  {Z.high(Nat.add(top,extra),B.extend(top,extra,x)) == Z.high(top,x) : Bool}

def extension_sign(top,extra,x):
  +top = top
  +extra = extra
  +x = x
  +sign = Z.high(top,x)
  +d = B.shift(top,Z.mask(extra))
  +y = B.extend(top,extra,x)
  +wide = Nat.add(top,extra)
  %Equal.sym(Bool,Z.high(wide,y),Nat.is_ge(y,Z.weight(wide)),Z.sign_threshold(wide,y)) :
    {_ == sign : Bool}
  %limit(top,extra) :
    {Nat.is_ge(y,_) == sign : Bool}
  %Equal.sym(Nat,y,copy(sign,d,x),shifted_sign(sign,top,extra,x)) :
    {Nat.is_ge(_,Nat.add(Z.weight(top),d)) == sign : Bool}
  %Equal.sym(Bool,sign,Nat.is_ge(x,Z.weight(top)),Z.sign_threshold(top,x)) :
    {Nat.is_ge(copy(_,d,x),Nat.add(Z.weight(top),d)) == _ : Bool}
  raised(x,Z.weight(top),d)

# Each word is interpreted with its own sign bit. The two signed
# values coincide after moving the subtractions to opposite sides.
law extension_value:
  for +top: Nat
  for +extra: Nat
  for +x: Nat
  {Nat.add(B.bias(Z.high(top,x),1n+top),B.extend(top,extra,x)) ==
   Nat.add(B.bias(Z.high(Nat.add(top,extra),B.extend(top,extra,x)),1n+Nat.add(top,extra)),x) : Nat}

def extension_value(top,extra,x):
  +top = top
  +extra = extra
  +x = x
  +y = B.extend(top,extra,x)
  +wide = Nat.add(top,extra)
  %Equal.sym(Bool,Z.high(wide,y),Z.high(top,x),extension_sign(top,extra,x)) :
    {Nat.add(B.bias(Z.high(top,x),1n+top),y) == Nat.add(B.bias(_,1n+wide),x) : Nat}
  B.signed_extension(top,extra,x)
