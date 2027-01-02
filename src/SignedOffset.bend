import Base
import ./Arithmetic.bend as D
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./FormalSubtract.bend as F
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Shift.bend as H
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./SignedMath.bend as M
import ./Threshold.bend as T
import ./Token.bend as J

# A Nat parameter represents an i32 exactly when adding zero at width 32
# returns that same pattern. The check imposes no signed range restriction.
def canonical(+n: Nat, +x: Nat, valid: Z.Below(x,Z.weight(n))) ->
  {S.sum(n,x,0n) == x : Nat}:
  +r = Nat.mod(Nat.add(x,0n),Z.weight(n))
  Equal.trans(Nat,S.sum(n,x,0n),r,x,D.addition(n,x,0n),
    %Equal.sym(Nat,Nat.add(x,0n),x,A.right_zero(x)) : {Nat.mod(_,Z.weight(n)) == x : Nat}
    R.exact(Z.mask(n),x,valid))

def fits(+n: Nat, +x: Nat, same: {S.sum(n,x,0n) == x : Nat}) ->
  Z.Below(x,Z.weight(n)):
  %same : Z.Below(_,Z.weight(n))
  %Equal.sym(Nat,S.sum(n,x,0n),Nat.mod(Nat.add(x,0n),Z.weight(n)),D.addition(n,x,0n)) :
    Z.Below(_,Z.weight(n))
  R.fits(Z.mask(n),Nat.add(x,0n))

# For both operations the packed branch is extensionally the same as
# expanding the left operand, even at a zero right operand.
def packed_value(op: S.Math, n: Nat, bits: List<&2,Bool>, y: Nat) ->
  {S.packed_result(op,n,bits,y) == S.result(op,n,B.value(bits),y) : Nat}:
  match y:
    case 0n: {==}
    case 1n+j: {==}

def packed_guard(op: S.Math, k: Nat, bits: List<&2,Bool>, y: Nat) ->
  {S.packed_safe(op,k,bits,y) == S.safe(op,k,B.value(bits),y) : Bool}:
  match y:
    case 0n: {==}
    case 1n+j: {==}

# The low n bits of -1-t are the complement of the low n bits of t.
def bits(n: Nat, +t: Nat) -> List<&2,Bool>:
  match n:
    case 0n: Nil{}
    case 1n+i: Bool.not(B.odd(t)) <> bits(i,B.half(t))

def push(+b: Bool, +xs: List<&2,Bool>) ->
  {B.value(b <> xs) == B.push(b,B.value(xs)) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def negative(n: Nat, +t: Nat) ->
  {B.value(bits(n,t)) == C.word(n,True{},t) : Nat}:
  match n:
    case 0n: {==}
    case 1n+i:
      +i = i
      +b = Bool.not(B.odd(t))
      +r = B.half(t)
      %negative(i,r) : {B.value(b <> bits(i,r)) == B.push(b,_) : Nat}
      push(b,bits(i,r))

# If w = -1-t, its unsigned pattern plus t equals the largest word m.
# The signed rank test for adding t is therefore exactly rank(x) <= w.
def endpoint(+h: Nat, +t: Nat, +w: Nat, +m: Nat, eq: {Nat.add(w,t) == m : Nat}) ->
  {Nat.add(Nat.add(h,t),w) == Nat.add(m,h) : Nat}:
  %eq : {Nat.add(Nat.add(h,t),w) == Nat.add(_,h) : Nat}
  %A.swap(h,Nat.add(w,t)) : {Nat.add(Nat.add(h,t),w) == _ : Nat}
  %A.swap(t,w) : {Nat.add(Nat.add(h,t),w) == Nat.add(h,_) : Nat}
  B.associate(h,t,w)

def positive(+k: Nat, +t: Nat, pair: Z.Below(t,Z.weight(k)) & Z.Below(t,Z.weight(k))) ->
  {Z.high(k,t) == False{} : Bool}:
  (p,q) = pair
  %G.positive(k,t,p) : {Z.high(k,_) == False{} : Bool}
  C.sign(k,False{},t,q)

def add_test(+k: Nat, +v: Nat, +t: Nat, pair: Z.Below(t,Z.weight(k)) & Z.Below(t,Z.weight(k))) ->
  {Nat.is_le(v,C.word(1n+k,True{},t)) == S.test(S.Plus{},k,v,S.rank(k,t)) : Bool}:
  (p,q) = pair
  +h = Z.weight(k)
  +w = C.word(1n+k,True{},t)
  %Equal.sym(Bool,Z.high(k,t),False{},positive(k,t,C.twice(t,h,p))) :
    {Nat.is_le(v,w) == T.test(k,v,S.offset(_,h,t),h) : Bool}
  T.upper(k,v,Nat.add(h,t),h,w,A.room(h,1n+h,t,R.self(h)),
          endpoint(h,t,w,Z.mask(1n+k),G.sum(1n+k,t,C.grow(k,t,q))))

# For w negative, rank(w) + h = w. The second bound is automatic,
# since w is below the modulus even before adding the rank v.
def sub_test(+k: Nat, +v: Nat, +w: Nat, fit: Z.Below(w,Z.weight(1n+k)),
             +neg: {Z.high(k,w) == True{} : Bool}) ->
  {Nat.is_le(v,w) == S.test(S.Minus{},k,S.rank(k,w),v) : Bool}:
  +h = Z.weight(k)
  +m = Z.weight(1n+k)
  %Equal.sym(Bool,Z.high(k,w),True{},neg) :
    {Nat.is_le(v,w) == S.test(S.Minus{},k,S.offset(_,h,w),v) : Bool}
  %Equal.sym(Nat,Nat.add(Nat.sub(w,h),h),w,D.restore(w,h,F.high(k,w,neg))) :
    {Nat.is_le(v,w) == S.representable(k,_,v) : Bool}
  %Equal.sym(Bool,Nat.is_lt(w,Nat.add(v,m)),True{},
    %A.swap(m,v) : {Nat.is_lt(w,_) == True{} : Bool}
    R.smaller(w,Nat.add(m,v),A.room(w,m,v,fit))) :
    {Nat.is_le(v,w) == Bool.and(Nat.is_le(v,w),_) : Bool}
  T.right(Nat.is_le(v,w))

def both(+k: Nat, +x: Nat, +t: Nat, pair: Z.Below(t,Z.weight(k)) & Z.Below(t,Z.weight(k)),
         valid: Z.Below(x,Z.weight(1n+k))) ->
  {S.safe(S.Plus{},k,x,t) == S.safe(S.Minus{},k,C.word(1n+k,True{},t),x) : Bool}:
  (p,q) = pair
  +v = S.rank(k,x)
  +w = C.word(1n+k,True{},t)
  %M.correct(S.Plus{},k,x,t,valid) : {_ == S.safe(S.Minus{},k,w,x) : Bool}
  %M.correct(S.Minus{},k,w,x,C.fits(1n+k,True{},t)) :
    {S.test(S.Plus{},k,v,S.rank(k,t)) == _ : Bool}
  %add_test(k,v,t,C.twice(t,Z.weight(k),p)) :
    {_ == S.test(S.Minus{},k,S.rank(k,w),v) : Bool}
  sub_test(k,v,w,C.fits(1n+k,True{},t),C.sign(k,True{},t,q))

law guards:
  for +k: Nat
  for +x: Nat
  for +t: Nat
  for small: Z.Below(t,Z.weight(k))
  for valid: Z.Below(x,Z.weight(1n+k))
  {S.safe(S.Plus{},k,x,t) == S.safe(S.Minus{},k,C.word(1n+k,True{},t),x) : Bool}

def guards(k,x,t,small,valid):
  both(k,x,t,C.twice(t,Z.weight(k),small),valid)

# Modulo 2^n every word and its n-bit complement add to 2^n - 1.
# This also holds when the argument itself exceeds the word size.
def mask_sum(+n: Nat, +z: Nat) ->
  R.Cong(Z.mask(n),Nat.add(z,C.word(n,True{},z)),Z.mask(n)):
  +m = Z.mask(n)
  +w = C.word(n,True{},z)
  +q = Nat.mod(z,Z.weight(n))
  %A.swap(w,z) : R.Cong(m,_,m)
  %C.negative(n,z) : R.Cong(m,Nat.add(w,z),_)
  %H.low(n,z) : R.Cong(m,Nat.add(w,z),Nat.add(w,_))
  R.left(m,w,z,q,R.flip(m,q,z,R.reduce(m,z)))

# z = x+t and d = (-1-t)-x. Moving x next to d cancels the
# subtraction modulo the word size, so z+d is the all-ones word.
def cancel_offset(+n: Nat, +t: Nat, +x: Nat, valid: Z.Below(x,Z.weight(n))) ->
  R.Cong(Z.mask(n),Nat.add(Nat.add(x,t),S.difference(n,C.word(n,True{},t),x)),Z.mask(n)):
  +m = Z.mask(n)
  +w = C.word(n,True{},t)
  +d = S.difference(n,w,x)
  %Equal.sym(Nat,Nat.add(Nat.add(x,t),d),Nat.add(x,Nat.add(t,d)),B.associate(x,t,d)) :
    R.Cong(m,_,m)
  %M.swap_middle(t,x,d) : R.Cong(m,_,m)
  R.join(m,Nat.add(t,Nat.add(x,d)),Nat.add(t,w),m,
         R.left(m,t,Nat.add(x,d),w,D.borrowed(n,w,x,valid)),mask_sum(n,t))

# The result word is the n-bit complement of x+t.
def answer(n: Nat, t: Nat, x: Nat) -> Nat:
  C.word(n,True{},Nat.add(x,t))

def difference(+n: Nat, +t: Nat, +x: Nat, valid: Z.Below(x,Z.weight(n))) ->
  {S.difference(n,C.word(n,True{},t),x) == answer(n,t,x) : Nat}:
  +m = Z.mask(n)
  +w = C.word(n,True{},t)
  +z = Nat.add(x,t)
  +d = S.difference(n,w,x)
  +y = answer(n,t,x)
  R.unique(m,d,y,D.subtract_fits(n,w,x,C.fits(n,True{},t)),C.fits(n,True{},z),
    R.cancel(m,z,d,y,R.join(m,Nat.add(z,d),m,Nat.add(z,y),
      cancel_offset(n,t,x,valid),R.flip(m,Nat.add(z,y),m,mask_sum(n,z)))))

def result(+k: Nat, +x: Nat, +t: Nat, small: Z.Below(t,Z.weight(k)),
           bounds: Z.Below(x,Z.weight(1n+k)) & Z.Below(x,Z.weight(1n+k))) ->
  {S.calculate_at(k,S.Minus{},False{},S.Exact{},S.Good{S.Flags{bits(1n+k,t)}},S.word(x)) ==
   S.checked(S.safe(S.Plus{},k,x,t),answer(1n+k,t,x)) : S.Value}:
  (guard_fit,value_fit) = bounds
  +n : Nat = 1n+k
  +bs = bits(n,t)
  +w = C.word(n,True{},t)
  +v = S.packed_result(S.Minus{},n,bs,x)
  +ok = S.safe(S.Plus{},k,x,t)
  %Equal.sym(Bool,S.packed_safe(S.Minus{},k,bs,x),S.safe(S.Minus{},k,B.value(bs),x),
             packed_guard(S.Minus{},k,bs,x)) :
    {S.checked(_,v) == S.checked(ok,answer(n,t,x)) : S.Value}
  %Equal.sym(Nat,v,S.difference(n,B.value(bs),x),packed_value(S.Minus{},n,bs,x)) :
    {S.checked(S.safe(S.Minus{},k,B.value(bs),x),_) == S.checked(ok,answer(n,t,x)) : S.Value}
  %Equal.sym(Nat,B.value(bs),w,negative(n,t)) :
    {S.checked(S.safe(S.Minus{},k,_,x),S.difference(n,_,x)) == S.checked(ok,answer(n,t,x)) : S.Value}
  %guards(k,x,t,small,guard_fit) :
    {S.checked(_,S.difference(n,w,x)) == S.checked(ok,answer(n,t,x)) : S.Value}
  Equal.cong(Nat,S.Value,y => S.checked(ok,y),S.difference(n,w,x),answer(n,t,x),difference(n,t,x,value_fit))

law outcome:
  for +k: Nat
  for +x: Nat
  for +t: Nat
  for small: Z.Below(t,Z.weight(k))
  for valid: Z.Below(x,Z.weight(1n+k))
  {S.calculate_at(k,S.Minus{},False{},S.Exact{},S.Good{S.Flags{bits(1n+k,t)}},S.word(x)) ==
   S.checked(S.safe(S.Plus{},k,x,t),answer(1n+k,t,x)) : S.Value}

def outcome(k,x,t,small,valid):
  result(k,x,t,small,C.twice(x,Z.weight(1n+k),valid))

# The entry test checks that x is a word, then checks defined(x+t).
def permits(+canonical: Bool, safe: Bool, v: Nat) -> S.Value:
  +sum = S.checked(safe,v)
  S.choose(S.bit(canonical),S.binary(S.Eq{},S.Exact{},sum,sum),S.bit(False{}))

def separate(canonical: Bool, safe: Bool, v: Nat, ok: J.Active(permits(canonical,safe,v))) ->
  A.Truth(canonical) & {safe == True{} : Bool}:
  match canonical safe:
    case True{} True{}: (Unit{},{==})
    case True{} False{}: match ok:
    case False{} _: match ok:

def value(+k: Nat, +x: Nat, +t: Nat, small: Z.Below(t,Z.weight(k)),
          input: A.Truth(Nat.is_eq(S.sum(1n+k,x,0n),x)) & {S.safe(S.Plus{},k,x,t) == True{} : Bool}) ->
  {S.calculate_at(k,S.Minus{},False{},S.Exact{},S.Good{S.Flags{bits(1n+k,t)}},S.word(x)) ==
   S.word(answer(1n+k,t,x)) : S.Value}:
  (p,q) = input
  +n : Nat = 1n+k
  valid = fits(n,x,Q.identical(S.sum(n,x,0n),x,p))
  %q : {S.calculate_at(k,S.Minus{},False{},S.Exact{},S.Good{S.Flags{bits(n,t)}},S.word(x)) ==
        S.checked(_,answer(n,t,x)) : S.Value}
  outcome(k,x,t,small,valid)

def entry(+k: Nat, +x: Nat, +t: Nat) -> S.Value:
  permits(Nat.is_eq(S.sum(1n+k,x,0n),x),S.safe(S.Plus{},k,x,t),S.sum(1n+k,x,t))

def allowed(+k: Nat, +x: Nat, +t: Nat, small: Z.Below(t,Z.weight(k)),
            ok: {entry(k,x,t) == S.bit(True{}) : S.Value}) ->
  {S.calculate_at(k,S.Minus{},False{},S.Exact{},S.Good{S.Flags{bits(1n+k,t)}},S.word(x)) ==
   S.word(answer(1n+k,t,x)) : S.Value}:
  +n : Nat = 1n+k
  value(k,x,t,small,separate(Nat.is_eq(S.sum(n,x,0n),x),S.safe(S.Plus{},k,x,t),
                              S.sum(n,x,t),J.yes(entry(k,x,t),ok)))

# Value as a natural, with the large mask left compact on open inputs.
def expected(n: Nat, x: Nat) -> Nat:
  match x:
    case 0n: Nat.sub(Z.mask(n),0n)
    case 1n+j: Nat.sub(Z.mask(n),1n+j)

def expected_eq(n: Nat, x: Nat) ->
  {Nat.sub(Z.mask(n),x) == expected(n,x) : Nat}:
  match x:
    case 0n: {==}
    case 1n+j: {==}

# At t = 0 the guard is unconditional. There is no unsigned
# borrow either, since every input is at most the all-ones word.
def exact(+n: Nat, +x: Nat, bounds: Z.Below(x,Z.weight(n)) & Z.Below(x,Z.weight(n))) ->
  {answer(n,0n,x) == expected(n,x) : Nat}:
  (p,q) = bounds
  %difference(n,0n,x,p) : {_ == expected(n,x) : Nat}
  %expected_eq(n,x) : {S.difference(n,C.word(n,True{},0n),x) == _ : Nat}
  %Equal.sym(Nat,C.word(n,True{},0n),Z.mask(n),C.ones(n)) :
    {S.difference(n,_,x) == Nat.sub(Z.mask(n),x) : Nat}
  F.exact(n,Z.mask(n),x,q)

law complement:
  for +n: Nat
  for +x: Nat
  for valid: Z.Below(x,Z.weight(n))
  {answer(n,0n,x) == expected(n,x) : Nat}

def complement(n,x,valid):
  exact(n,x,C.twice(x,Z.weight(n),valid))

def invert(+k: Nat, +x: Nat, bounds: Z.Below(x,Z.weight(1n+k)) & Z.Below(x,Z.weight(1n+k))) ->
  {S.calculate_at(k,S.Minus{},False{},S.Exact{},S.Good{S.Flags{bits(1n+k,0n)}},S.word(x)) ==
   S.word(expected(1n+k,x)) : S.Value}:
  (p,q) = bounds
  %complement(1n+k,x,q) :
    {S.calculate_at(k,S.Minus{},False{},S.Exact{},S.Good{S.Flags{bits(1n+k,0n)}},S.word(x)) ==
     S.word(_) : S.Value}
  outcome(k,x,0n,Unit{},p)
