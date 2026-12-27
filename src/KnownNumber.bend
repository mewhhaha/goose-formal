import Base
import ./Bits.bend as B
import ./ConstantWrap.bend as Wrap
import ./Mask.bend as Mask
import ./Positive.bend as Positive
import ./ProbeTable.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Visits.bend as V

# Steps for generated proofs. A path that has found a number equal to a
# literal can settle every later test of that number by evaluation.
def apart(+c: Cmp, h: {EQ{} == c : Cmp}, other: {Cmp.is_eq(c) == False{} : Bool}) -> Empty:
  V.never(%other : {_ == True{} : Bool}
    %h : {Cmp.is_eq(_) == True{} : Bool}
    {==})

def equal(+a: Nat, +b: Nat, h: {EQ{} == Nat.cmp(a,b) : Cmp}) -> {b == a : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: Empty.absurd({1n+q == 0n : Nat},apart(LT{},h,{==}))
    case 1n+p 0n: Empty.absurd({0n == 1n+p : Nat},apart(GT{},h,{==}))
    case 1n+p 1n+q:
      %equal(p,q,h) : {1n+q == 1n+_ : Nat}
      {==}

# Two numbers that are equal in signed order are equal.
def unsigned(p: Bool, q: Bool, +a: Nat, +b: Nat, h: {EQ{} == Z.order(p,q,a,b) : Cmp}) -> {EQ{} == Nat.cmp(a,b) : Cmp}:
  match p q:
    case True{} True{}: h
    case False{} False{}: h
    case True{} False{}: Empty.absurd({EQ{} == Nat.cmp(a,b) : Cmp},apart(LT{},h,{==}))
    case False{} True{}: Empty.absurd({EQ{} == Nat.cmp(a,b) : Cmp},apart(GT{},h,{==}))

def signed(+x: Nat, +k: Nat, h: {EQ{} == Z.compare(x,k) : Cmp}) -> {EQ{} == Nat.cmp(x,k) : Cmp}:
  unsigned(Z.high(63n,x),Z.high(63n,k),x,k,h)

def flag(~f: Nat -> Bool, +x: Nat, +k: Nat, h: {EQ{} == Nat.cmp(x,k) : Cmp}) -> {f(k) == f(x) : Bool}:
  %equal(x,k,h) : {f(k) == f(_) : Bool}
  {==}

def number(~f: Nat -> Nat, +x: Nat, +k: Nat, h: {EQ{} == Nat.cmp(x,k) : Cmp}) -> {f(k) == f(x) : Nat}:
  %equal(x,k,h) : {f(k) == f(_) : Nat}
  {==}

def order(~f: Nat -> Cmp, +x: Nat, +k: Nat, h: {EQ{} == Nat.cmp(x,k) : Cmp}) -> {f(k) == f(x) : Cmp}:
  %equal(x,k,h) : {f(k) == f(_) : Cmp}
  {==}

# A test of literals only.
def closed(+a: Bool, +b: Bool, same: {a == b : Bool}) -> {a == b : Bool}:
  same

# A number that is worked out from literals only.
def counted(+a: Nat, +b: Nat, same: {a == b : Nat}) -> {a == b : Nat}:
  same

# A number with a bit from 2^k on is greater than every smaller literal.
def over(x: Nat, a: Nat, b: Nat, h: {True{} == Nat.is_ge(x,b) : Bool}, lt: {Nat.is_lt(a,b) == True{} : Bool}) ->
  {GT{} == Nat.cmp(x,a) : Cmp}:
  match x a b:
    case 0n 0n 0n: Empty.absurd({GT{} == EQ{} : Cmp},V.never(lt))
    case 0n 1n+q 0n: Empty.absurd({GT{} == LT{} : Cmp},V.never(lt))
    case 1n+p 0n _: {==}
    case 1n+p 1n+q 0n: Empty.absurd({GT{} == Nat.cmp(p,q) : Cmp},V.never(lt))
    case 0n 0n 1n+r: Empty.absurd({GT{} == EQ{} : Cmp},V.never(Equal.sym(Bool,True{},False{},h)))
    case 0n 1n+q 1n+r: Empty.absurd({GT{} == LT{} : Cmp},V.never(Equal.sym(Bool,True{},False{},h)))
    case 1n+p 1n+q 1n+r: over(p,q,r,h,lt)

def wide(+x: Nat, +a: Nat, +k: Nat, h: {True{} == Z.high(k,x) : Bool}, lt: {Nat.is_lt(a,Z.weight(k)) == True{} : Bool}) ->
  {GT{} == Nat.cmp(x,a) : Cmp}:
  over(x,a,Z.weight(k),
    %Z.sign_threshold(k,x) : {True{} == _ : Bool} h,lt)

# A mask of the lowest n bits leaves no more than n bits.
def masked(+n: Nat, +rest: Nat, +more: Nat, +all: Nat, +x: Nat, +v: Nat, same: {B.masked(Nat.add(n,rest),x,Z.mask(n)) == v : Nat},
           sum: {Nat.add(more,n) == all : Nat}) -> Z.Below(v,Z.weight(all)):
  %sum : Z.Below(v,Z.weight(_))
  %same : Z.Below(_,Z.weight(Nat.add(more,n)))
  %Equal.sym(Nat,B.masked(Nat.add(n,rest),x,Z.mask(n)),B.low(n,x),Mask.low_mask(n,rest,x)) : Z.Below(_,Z.weight(Nat.add(more,n)))
  Positive.widen(more,n,B.low(n,x),B.low_fits(n,x))

# `(1 << n) - 1` does not overflow. The kernel would write out the power of
# two if it had to evaluate this test.
def mask(~g: Nat -> Nat, +x: Nat, +k: Nat, h: {EQ{} == Nat.cmp(x,k) : Cmp},
         small: Z.Below(g(k),63n), bound: Z.Below(g(k),63n), count: Z.Below(g(k),64n)) ->
  {True{} == S.safe(S.Minus{},63n,Wrap.power(g(x)),1n) : Bool}:
  +n = g(k)
  %equal(x,k,h) : {True{} == S.safe(S.Minus{},63n,Wrap.power(g(_)),1n) : Bool}
  %Equal.sym(Nat,Wrap.power(n),Z.weight(n),Wrap.packed(n,small,count)) :
    {True{} == S.safe(S.Minus{},63n,_,1n) : Bool}
  %Equal.sym(Nat,Z.weight(n),1n+Z.mask(n),Wrap.successor(n)) : {True{} == S.safe(S.Minus{},63n,_,1n) : Bool}
  Equal.sym(Bool,S.safe(S.Minus{},63n,1n+Z.mask(n),1n),True{},
    Wrap.positive(63n,Z.mask(n),T.sign(63n,Z.weight(n),T.small(n,63n,bound)),{==}))

# An XOR with the sign bit, once as a literal and once as `-2^63`.
def topped(n: Nat) -> List<&2,Bool>:
  match n:
    case 0n: True{} <> Nil{}
    case 1n+k: False{} <> topped(k)

def flipped(b: Bool) -> {Bool.xor(True{},b) == Bool.xor(b,True{}) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def kept(b: Bool) -> {Bool.xor(False{},b) == Bool.xor(b,False{}) : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def toggle(n: Nat, +x: Nat) -> {B.exclusive_bits(1n+n,x,B.shift(n,1n)) == S.pattern_xor(1n+n,topped(n),x) : Nat}:
  match n:
    case 0n:
      %flipped(B.odd(x)) : {B.push(Bool.xor(True{},B.odd(x)),0n) == B.push(_,0n) : Nat}
      {==}
    case 1n++k:
      +y = B.shift(k,1n)
      %Equal.sym(Bool,B.odd(Z.twice(y)),False{},B.even(y)) :
        {B.push(Bool.xor(_,B.odd(x)),B.exclusive_bits(1n+k,B.half(x),B.half(Z.twice(y)))) ==
         B.push(Bool.xor(B.odd(x),False{}),S.pattern_xor(1n+k,topped(k),B.half(x))) : Nat}
      %Equal.sym(Nat,B.half(Z.twice(y)),y,B.halve(y)) :
        {B.push(Bool.xor(False{},B.odd(x)),B.exclusive_bits(1n+k,B.half(x),_)) ==
         B.push(Bool.xor(B.odd(x),False{}),S.pattern_xor(1n+k,topped(k),B.half(x))) : Nat}
      %toggle(k,B.half(x)) :
        {B.push(Bool.xor(False{},B.odd(x)),B.exclusive_bits(1n+k,B.half(x),y)) ==
         B.push(Bool.xor(B.odd(x),False{}),_) : Nat}
      %kept(B.odd(x)) :
        {B.push(Bool.xor(False{},B.odd(x)),B.exclusive_bits(1n+k,B.half(x),y)) ==
         B.push(_,B.exclusive_bits(1n+k,B.half(x),y)) : Nat}
      {==}

def spread(+n: Nat, +x: Nat, y: Nat) -> {B.exclusive_bits(n,x,y) == B.exclusive(n,x,y) : Nat}:
  match y:
    case 0n: {==}
    case 1n+t: {==}

def seeded(+n: Nat, +bits: List<&2,Bool>, x: Nat) -> {S.pattern_xor(n,bits,x) == S.seeded(n,bits,x) : Nat}:
  match x:
    case 0n: {==}
    case 1n+y: {==}

# The width stays a variable, since the kernel would write out 2^63.
def sign(+n: Nat, +x: Nat, +one: Nat, h: {1n == one : Nat}) ->
  {B.exclusive(1n+n,x,B.shift(n,one)) == S.seeded(1n+n,topped(n),x) : Nat}:
  %h : {B.exclusive(1n+n,x,B.shift(n,_)) == S.seeded(1n+n,topped(n),x) : Nat}
  %spread(1n+n,x,B.shift(n,1n)) : {_ == S.seeded(1n+n,topped(n),x) : Nat}
  %seeded(1n+n,topped(n),x) : {B.exclusive_bits(1n+n,x,B.shift(n,1n)) == _ : Nat}
  toggle(n,x)

def negated(+n: Nat, +x: Nat, +one: Nat, h: {1n == one : Nat}, wide: {1n+n == 64n : Nat}, unit: {Z.mask(Nat.sub(64n,n)) == one : Nat},
            +bits: List<&2,Bool>, same: {topped(n) == bits : List<&2,Bool>}) ->
  {B.xor_negative(x,n) == S.seeded(64n,bits,x) : Nat}:
  %same : {B.xor_negative(x,n) == S.seeded(64n,_,x) : Nat}
  %Equal.sym(Nat,B.xor_negative(x,n),B.exclusive(64n,x,B.boundary(True{},n)),B.xor_boundary(x,n)) :
    {_ == S.seeded(64n,topped(n),x) : Nat}
  %Equal.sym(Nat,Z.mask(Nat.sub(64n,n)),one,unit) :
    {B.exclusive(64n,x,B.shift(n,_)) == S.seeded(64n,topped(n),x) : Nat}
  %wide : {B.exclusive(_,x,B.shift(n,one)) == S.seeded(_,topped(n),x) : Nat}
  sign(n,x,one,h)

def signed_flip(+x: Nat) ->
  {B.xor_negative(x,63n) == S.seeded(64n,B.expand([0n,0n,0n,0n,0n,0n,0n,0n,0n,1n],64n),x) : Nat}:
  negated(63n,x,1n,{==},{==},{==},B.expand([0n,0n,0n,0n,0n,0n,0n,0n,0n,1n],64n),{==})
