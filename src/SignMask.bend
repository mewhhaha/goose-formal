import Base
import ./Arithmetic.bend as J
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Conversion.bend as X
import ./Mask.bend as M
import ./Positive.bend as P
import ./Semantics.bend as S
import ./Shift.bend as H
import ./Signed.bend as Z
import ./Width.bend as W

# x >> 31 is -1 for a negative i32 and zero otherwise. Its complement
# keeps or clears every bit of another word.
def repeat(n: Nat, +t: Bool) -> List<&2,Bool>:
  match n:
    case 0n: Nil{}
    case 1n+k: t <> repeat(k,t)

def spread(+s: Bool) -> {C.flip(s,False{}) == s : Bool}:
  match s:
    case True{}: {==}
    case False{}: {==}

def inverted(s: Bool) -> {Bool.xor(s,True{}) == Bool.not(s) : Bool}:
  match s:
    case True{}: {==}
    case False{}: {==}

def flipped(n: Nat, +s: Bool) ->
  {B.xor(B.digits(n,C.word(n,s,0n)),B.ones(n)) == repeat(n,Bool.not(s)) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +w = C.word(k,s,0n)
      %Equal.sym(Nat,C.word(1n+k,s,0n),B.push(C.flip(s,False{}),w),C.take(k,s,False{},0n)) :
        {B.xor(B.digits(1n+k,_),B.ones(1n+k)) == repeat(1n+k,Bool.not(s)) : List<&2,Bool>}
      %Equal.sym(Bool,C.flip(s,False{}),s,spread(s)) :
        {B.xor(B.digits(1n+k,B.push(_,w)),B.ones(1n+k)) == repeat(1n+k,Bool.not(s)) : List<&2,Bool>}
      %Equal.sym(Bool,B.odd(B.push(s,w)),s,M.low_bit(s,w)) :
        {Bool.xor(_,True{}) <> B.xor(B.digits(k,B.half(B.push(s,w))),B.ones(k)) == repeat(1n+k,Bool.not(s)) : List<&2,Bool>}
      %Equal.sym(Nat,B.half(B.push(s,w)),w,M.rest(s,w)) :
        {Bool.xor(s,True{}) <> B.xor(B.digits(k,_),B.ones(k)) == repeat(1n+k,Bool.not(s)) : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,B.xor(B.digits(k,w),B.ones(k)),repeat(k,Bool.not(s)),flipped(k,s)) :
        {Bool.xor(s,True{}) <> _ == repeat(1n+k,Bool.not(s)) : List<&2,Bool>}
      %inverted(s) : {Bool.xor(s,True{}) <> repeat(k,Bool.not(s)) == _ <> repeat(k,Bool.not(s)) : List<&2,Bool>}
      {==}

def kept(n: Nat, +x: Nat) -> {B.intersect(B.digits(n,x),repeat(n,True{})) == B.digits(n,x) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(List<&2,Bool>,B.intersect(B.digits(k,B.half(x)),repeat(k,True{})),B.digits(k,B.half(x)),kept(k,B.half(x))) :
        {B.odd(x) <> _ == B.digits(1n+k,x) : List<&2,Bool>}
      {==}

def cleared(n: Nat, +x: Nat) -> {B.value(B.intersect(B.digits(n,x),repeat(n,False{}))) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat,B.value(B.intersect(B.digits(k,B.half(x)),repeat(k,False{}))),0n,cleared(k,B.half(x))) :
        {Z.twice(_) == 0n : Nat}
      {==}

def selected(+n: Nat, +t: Bool, +x: Nat) ->
  {B.value(B.intersect(B.digits(n,x),repeat(n,t))) == Bool.pick(Nat,t,B.low(n,x),0n) : Nat}:
  match t:
    case True{}:
      %Equal.sym(List<&2,Bool>,B.intersect(B.digits(n,x),repeat(n,True{})),B.digits(n,x),kept(n,x)) :
        {B.value(_) == B.low(n,x) : Nat}
      {==}
    case False{}: cleared(n,x)

# A word is a sign and a magnitude of one bit less.
def part(+n: Nat, +x: Nat) -> Nat:
  C.word(1n+n,B.test(n,x),x)

def rebuilt(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(1n+n))) -> {C.word(1n+n,B.test(n,x),part(n,x)) == x : Nat}:
  Equal.trans(Nat,C.word(1n+n,B.test(n,x),part(n,x)),B.low(1n+n,x),x,C.inverse(1n+n,B.test(n,x),x),B.recover(1n+n,x,fit))

def magnitudes(+n: Nat, +x: Nat) -> Z.Below(part(n,x),Z.weight(n)) & Z.Below(part(n,x),Z.weight(n)):
  C.twice(part(n,x),Z.weight(n),C.magnitude(n,x))

def sign(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(1n+n))) -> {Z.high(n,x) == B.test(n,x) : Bool}:
  %rebuilt(n,x,fit) : {Z.high(n,_) == B.test(n,x) : Bool}
  C.sign(n,B.test(n,x),part(n,x),C.magnitude(n,x))

def copies(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(n))) -> Z.Below(x,Z.weight(n)) & Z.Below(x,Z.weight(n)):
  C.twice(x,Z.weight(n),fit)

# The widths stay open here, so that no weight is expanded.
def larger(+e: Nat, +k: Nat, +w: Nat, +x: Nat, eq: {Nat.add(e,k) == w : Nat}, fit: Z.Below(x,Z.weight(k))) ->
  Z.Below(x,Z.weight(w)):
  %eq : Z.Below(x,Z.weight(_))
  P.widen(e,k,x,fit)

def extended(+n: Nat, +k: Nat, +w: Nat, +s: Bool, +x: Nat, eq: {Nat.add(1n+n,k) == w : Nat},
             fit: Z.Below(x,Z.weight(n)) & Z.Below(x,Z.weight(n))) ->
  {B.extend(n,k,C.word(1n+n,s,x)) == C.word(w,s,x) : Nat}:
  %eq : {B.extend(n,k,C.word(1n+n,s,x)) == C.word(_,s,x) : Nat}
  X.extend_signed(n,k,s,x,fit)

def quotient(+s: Bool, +x: Nat, one: Z.Below(x,Z.weight(31n)) & Z.Below(x,Z.weight(31n)),
             two: Z.Below(x,Z.weight(31n)) & Z.Below(x,Z.weight(31n))) ->
  {B.low(32n,S.signed_shift(B.extend(31n,32n,C.word(32n,s,x)),31n)) == C.word(32n,s,0n) : Nat}:
  (a,b) = two
  %Equal.sym(Nat,B.extend(31n,32n,C.word(32n,s,x)),C.word(64n,s,x),extended(31n,32n,64n,s,x,{==},one)) :
    {B.low(32n,S.signed_shift(_,31n)) == C.word(32n,s,0n) : Nat}
  %Equal.sym(Nat,S.signed_shift(C.word(64n,s,x),31n),C.word(64n,s,B.high(31n,x)),
    W.arithmetic64(31n,32n,s,x,({==},{==}),{==},{==},larger(32n,31n,63n,x,{==},a))) :
    {B.low(32n,_) == C.word(32n,s,0n) : Nat}
  %Equal.sym(Nat,B.high(31n,x),0n,C.zero(31n,x,b)) : {B.low(32n,C.word(64n,s,_)) == C.word(32n,s,0n) : Nat}
  C.lower(32n,32n,s,0n)

def shifted(+i: Nat, fit: Z.Below(i,Z.weight(32n))) ->
  {B.low(32n,S.signed_shift(B.extend(31n,32n,i),31n)) == C.word(32n,B.test(31n,i),0n) : Nat}:
  +s = B.test(31n,i)
  %rebuilt(31n,i,fit) : {B.low(32n,S.signed_shift(B.extend(31n,32n,_),31n)) == C.word(32n,s,0n) : Nat}
  quotient(s,part(31n,i),magnitudes(31n,i),magnitudes(31n,i))

def unchanged(+n: Nat, +x: Nat, fit: {B.low(n,x) == x : Nat}) -> {S.sum(n,x,0n) == x : Nat}:
  %Equal.sym(Nat,S.sum(n,x,0n),Nat.mod(Nat.add(x,0n),Z.weight(n)),J.addition(n,x,0n)) : {_ == x : Nat}
  %Equal.sym(Nat,Nat.add(x,0n),x,A.right_zero(x)) : {Nat.mod(_,Z.weight(n)) == x : Nat}
  %Equal.sym(Nat,Nat.mod(x,Z.weight(n)),B.low(n,x),H.low(n,x)) : {_ == x : Nat}
  fit
