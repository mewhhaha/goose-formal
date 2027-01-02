import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Leb.bend as D
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G

# Compare the low word with -2^k in two ways. The source comparison
# walks the bits from low to high. The constant writer checks whether
# the sign-extended word reaches the same bound using S.lower_bound.

def never(b: Bool) -> {False{} == Bool.and(b,False{}) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def last_bit(+x: Nat,+m: Nat) ->
  {Nat.is_eq(x,1n+Z.twice(m)) == Bool.and(B.odd(x),Nat.is_eq(B.half(x),m)) : Bool}:
  match x m:
    case 0n _: {==}
    case 1n 0n: {==}
    case 1n 1n+_: {==}
    case 2n+i 0n: never(B.odd(i))
    case 2n+i 1n+j: last_bit(i,j)

def next(+bit: Bool,less: Bool) -> Bool:
  Bool.pick(Bool,Bool.xor(bit,True{}),True{},less)

def carried(+bit: Bool,+less: Bool,+full: Bool) ->
  {Bool.and(Bool.not(next(bit,less)),full) ==
   Bool.and(Bool.not(less),Bool.and(bit,full)) : Bool}:
  match bit less:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} _: {==}

# The last bit is the sign. The lower bits can meet a run of ones
# only at equality, and then we keep the order of the earlier bits.
def against_ones(+n: Nat,+x: Nat,+less: Bool,fit: Z.Below(x,Z.weight(1n+n))) ->
  {Bool.not(B.signed_below(B.digits(1n+n,x),B.ones(1n+n),less)) ==
   Bool.or(Bool.not(Nat.is_ge(x,Z.weight(n))),Bool.and(Bool.not(less),Nat.is_eq(x,Z.mask(1n+n)))) : Bool}:
  match n x:
    case 0n 0n: {==}
    case 0n 1n:
      match less:
        case True{}: {==}
        case False{}: {==}
    case 0n 2n:
      match fit:
    case 0n 3n+_:
      match fit:
    case 1n+j +v:
      +j = j
      +y = B.half(v)
      +bit = B.odd(v)
      +lo = next(bit,less)
      +lhs = Bool.not(B.signed_below(B.digits(1n+j,y),B.ones(1n+j),lo))
      +neg = Nat.is_ge(y,Z.weight(j))
      +full = Nat.is_eq(y,Z.mask(1n+j))
      %Equal.sym(Bool,Nat.is_ge(v,Z.weight(1n+j)),neg,G.scaled(1n,v,Z.weight(j))) :
        {lhs == Bool.or(Bool.not(_),Bool.and(Bool.not(less),Nat.is_eq(v,Z.mask(2n+j)))) : Bool}
      %Equal.sym(Bool,Nat.is_eq(v,Z.mask(2n+j)),Bool.and(bit,full),last_bit(v,Z.mask(1n+j))) :
        {lhs == Bool.or(Bool.not(neg),Bool.and(Bool.not(less),_)) : Bool}
      %carried(bit,less,full) : {lhs == Bool.or(Bool.not(neg),_) : Bool}
      against_ones(j,y,lo,B.halves(v,Z.weight(1n+j),fit))

def at_maximum(+x: Nat,+m: Nat,fit: Z.Below(x,1n+m)) ->
  {Nat.is_eq(x,m) == Nat.is_ge(x,m) : Bool}:
  match x m:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+i 0n:
      Empty.absurd({False{} == True{} : Bool},B.impossible(i,fit))
    case 1n+i 1n+j: at_maximum(i,j,fit)

def zero_step(+k: Nat,+n: Nat,+q: Nat,b: Bool) ->
  {B.signed_below(b <> B.digits(Nat.add(k,1n+n),q),False{} <> B.zeros(k,B.ones(1n+n)),False{}) ==
   B.signed_below(B.digits(Nat.add(k,1n+n),q),B.zeros(k,B.ones(1n+n)),False{}) : Bool}:
  match k b:
    case 0n True{}: {==}
    case 0n False{}: {==}
    case 1n+_ True{}: {==}
    case 1n+_ False{}: {==}

# A low zero cannot make the operand smaller than the bound.
def skip_zeroes(+k: Nat,+n: Nat,+x: Nat) ->
  {B.signed_below(B.digits(Nat.add(k,1n+n),x),B.zeros(k,B.ones(1n+n)),False{}) ==
   B.signed_below(B.digits(1n+n,B.high(k,x)),B.ones(1n+n),False{}) : Bool}:
  match k:
    case 0n: {==}
    case 1n+j:
      +j = j
      +q = B.half(x)
      Equal.trans(Bool,
        B.signed_below(B.digits(1n+Nat.add(j,1n+n),x),B.zeros(1n+j,B.ones(1n+n)),False{}),
        B.signed_below(B.digits(Nat.add(j,1n+n),q),B.zeros(j,B.ones(1n+n)),False{}),
        B.signed_below(B.digits(1n+n,B.high(j,q)),B.ones(1n+n),False{}),
        zero_step(j,n,q,B.odd(x)),skip_zeroes(j,n,q))

def sign(+k: Nat,+n: Nat,+x: Nat) ->
  {Nat.is_ge(B.high(k,x),Z.weight(n)) == Z.high(Nat.add(k,n),x) : Bool}:
  %Equal.sym(Bool,Z.high(Nat.add(k,n),x),Nat.is_ge(x,Z.weight(Nat.add(k,n))),Z.sign_threshold(Nat.add(k,n),x)) :
    {Nat.is_ge(B.high(k,x),Z.weight(n)) == _ : Bool}
  %B.scale_weight(k,n) :
    {Nat.is_ge(B.high(k,x),Z.weight(n)) == Nat.is_ge(x,_) : Bool}
  Equal.sym(Bool,Nat.is_ge(x,B.shift(k,Z.weight(n))),Nat.is_ge(B.high(k,x),Z.weight(n)),G.scaled(k,x,Z.weight(n)))

# Once the k low zeroes are gone, the threshold is all ones. A word
# meets the bound if its sign bit is clear or the upper chunk is full.
def narrow(+k: Nat,+n: Nat,+x: Nat,
           fits: Z.Below(x,Z.weight(Nat.add(k,1n+n))) & Z.Below(x,Z.weight(Nat.add(k,1n+n)))) ->
  {Bool.not(B.signed_below(B.digits(Nat.add(k,1n+n),x),B.zeros(k,B.ones(1n+n)),False{})) ==
   Bool.or(Bool.not(Z.high(Nat.add(k,n),x)),Nat.is_ge(B.high(k,x),Z.mask(1n+n))) : Bool}:
  (p,q) = fits
  +v = B.high(k,x)
  +lhs = Bool.not(B.signed_below(B.digits(1n+n,v),B.ones(1n+n),False{}))
  %Equal.sym(Bool,B.signed_below(B.digits(Nat.add(k,1n+n),x),B.zeros(k,B.ones(1n+n)),False{}),
    B.signed_below(B.digits(1n+n,v),B.ones(1n+n),False{}),skip_zeroes(k,n,x)) :
    {Bool.not(_) == Bool.or(Bool.not(Z.high(Nat.add(k,n),x)),Nat.is_ge(v,Z.mask(1n+n))) : Bool}
  %sign(k,n,x) : {lhs == Bool.or(Bool.not(_),Nat.is_ge(v,Z.mask(1n+n))) : Bool}
  %at_maximum(v,Z.mask(1n+n),D.quotient(k,1n+n,x,p)) :
    {lhs == Bool.or(Bool.not(Nat.is_ge(v,Z.weight(n))),_) : Bool}
  against_ones(n,v,False{},D.quotient(k,1n+n,x,q))

# Dropping k low bits shifts the sign extension down by k places.
def lifted(k: Nat,+n: Nat,+d: Nat,+x: Nat) ->
  {B.high(k,Nat.add(B.shift(Nat.add(k,n),d),x)) == Nat.add(B.shift(n,d),B.high(k,x)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+j:
      +j = j
      +pad = B.shift(Nat.add(j,n),d)
      %Equal.sym(Nat,B.half(Nat.add(Z.twice(pad),x)),Nat.add(pad,B.half(x)),M.half_offset(pad,x)) :
        {B.high(j,_) == Nat.add(B.shift(n,d),B.high(j,B.half(x))) : Nat}
      lifted(j,n,d,B.half(x))

def cancel(hi: Nat,+x: Nat,+y: Nat) ->
  {Nat.is_ge(Nat.add(hi,x),Nat.add(hi,y)) == Nat.is_ge(x,y) : Bool}:
  match hi:
    case 0n: {==}
    case 1n+i: cancel(i,x,y)

# An all-ones extension adds the same offset to the upper chunk and
# its maximum. The carry test in S.lower_bound is therefore unchanged.
def raised(+n: Nat,+e: Nat,+x: Nat) ->
  {Z.high(Nat.add(n,e),1n+Nat.add(B.shift(n,Z.mask(e)),x)) == Nat.is_ge(x,Z.mask(n)) : Bool}:
  +pad = B.shift(n,Z.mask(e))
  +v : Nat = 1n+Nat.add(pad,x)
  +goal = Nat.is_ge(x,Z.mask(n))
  %Equal.sym(Bool,Z.high(Nat.add(n,e),v),Nat.is_ge(v,Z.weight(Nat.add(n,e))),Z.sign_threshold(Nat.add(n,e),v)) :
    {_ == goal : Bool}
  %A.limit(n,e) : {Nat.is_ge(v,_) == goal : Bool}
  %A.swap(pad,Z.mask(n)) : {Nat.is_ge(Nat.add(pad,x),_) == goal : Bool}
  cancel(pad,x,Z.mask(n))

def filled(+k: Nat,+n: Nat,+e: Nat,+x: Nat,+s: Bool) ->
  {Bool.or(Bool.not(s),Nat.is_ge(B.high(k,x),Z.mask(n))) ==
   Bool.or(Bool.not(s),Z.high(Nat.add(n,e),1n+B.high(k,B.fill(s,Nat.add(k,n),e,x)))) : Bool}:
  match s:
    case False{}: {==}
    case True{}:
      +q = B.high(k,x)
      +pad = B.shift(n,Z.mask(e))
      +v = B.fill(True{},Nat.add(k,n),e,x)
      %Equal.sym(Nat,B.high(k,v),Nat.add(pad,q),lifted(k,n,Z.mask(e),x)) :
        {Nat.is_ge(q,Z.mask(n)) == Z.high(Nat.add(n,e),1n+_) : Bool}
      Equal.sym(Bool,Z.high(Nat.add(n,e),1n+Nat.add(pad,q)),Nat.is_ge(q,Z.mask(n)),raised(n,e,q))

# There are k low bits, n further magnitude bits and one sign bit.
# Extending by e bits preserves the sign and the upper-chunk test.
def complete(+k: Nat,+n: Nat,+e: Nat,+x: Nat) ->
  {Bool.not(B.signed_below(B.digits(Nat.add(k,1n+n),B.low(Nat.add(k,1n+n),x)),B.zeros(k,B.ones(1n+n)),False{})) ==
   Bool.or(Bool.not(Z.high(Nat.add(Nat.add(k,n),e),B.extend(Nat.add(k,n),e,B.low(Nat.add(k,1n+n),x)))),
     Z.high(Nat.add(1n+n,e),1n+B.high(k,B.extend(Nat.add(k,n),e,B.low(Nat.add(k,1n+n),x))))) : Bool}:
  +w = Nat.add(k,1n+n)
  +t = Nat.add(k,n)
  +i = B.low(w,x)
  +v = B.extend(t,e,i)
  +s = Z.high(t,i)
  +lhs = Bool.not(B.signed_below(B.digits(w,i),B.zeros(k,B.ones(1n+n)),False{}))
  %Equal.sym(Bool,Z.high(Nat.add(t,e),v),s,A.extension_sign(t,e,i)) :
    {lhs == Bool.or(Bool.not(_),Z.high(Nat.add(1n+n,e),1n+B.high(k,v))) : Bool}
  %A.right_succ(k,n) :
    {lhs == Bool.or(Bool.not(s),Z.high(Nat.add(1n+n,e),1n+B.high(k,B.fill(s,_,e,i)))) : Bool}
  %filled(k,1n+n,e,i,s) : {lhs == _ : Bool}
  narrow(k,n,i,(B.low_fits(w,x),B.low_fits(w,x)))

# wb_i32 uses the inclusive lower endpoint of the one-byte range.
def lower32(+x: Nat) ->
  {Bool.not(B.signed_below(B.digits(32n,B.low(32n,x)),B.zeros(6n,B.ones(26n)),False{})) ==
   S.lower_bound(6n,B.extend(31n,32n,B.low(32n,x))) : Bool}:
  complete(6n,25n,32n,x)
