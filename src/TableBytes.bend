import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Endian.bend as E
import ./FlatMemory.bend as F
import ./Guards.bend as G
import ./Mask.bend as K
import ./RecordMemory.bend as M
import ./Residue.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Write.bend as T

# How the bytes of a table are read: its header as one i64, and a row at
# a scaled index. Widths stay parameters, so that no proof unfolds 2^32.

# A slice in an i64: the address below and the length above.
def low_pair(+w: Nat, +p: Nat, +n: Nat) -> {B.low(w,B.join(w,p,n)) == B.low(w,p) : Nat}:
  %A.swap(B.shift(w,n),p) : {B.low(w,_) == B.low(w,p) : Nat}
  K.low_offset(w,n,p)

def high_sum(+w: Nat, +n: Nat, +x: Nat) -> {B.high(w,Nat.add(B.shift(w,n),x)) == Nat.add(n,B.high(w,x)) : Nat}:
  match w:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,B.half(Nat.add(Z.twice(B.shift(k,n)),x)),Nat.add(B.shift(k,n),B.half(x)),K.half_offset(B.shift(k,n),x)) :
        {B.high(k,_) == Nat.add(n,B.high(k,B.half(x))) : Nat}
      high_sum(k,n,B.half(x))

def high_low(+w: Nat, +x: Nat) -> {B.high(w,B.low(w,x)) == 0n : Nat}:
  match w:
    case 0n: {==}
    case 1n+ +k:
      %B.low_step(k,x) : {B.high(k,B.half(_)) == 0n : Nat}
      %Equal.sym(Nat,B.half(B.push(B.odd(x),B.low(k,B.half(x)))),B.low(k,B.half(x)),K.rest(B.odd(x),B.low(k,B.half(x)))) :
        {B.high(k,_) == 0n : Nat}
      high_low(k,B.half(x))

def high_pair(+w: Nat, +p: Nat, +n: Nat, +fit: {B.low(w,p) == p : Nat}) -> {B.high(w,B.join(w,p,n)) == n : Nat}:
  %A.swap(B.shift(w,n),p) : {B.high(w,_) == n : Nat}
  %Equal.sym(Nat,B.high(w,Nat.add(B.shift(w,n),p)),Nat.add(n,B.high(w,p)),high_sum(w,n,p)) : {_ == n : Nat}
  %fit : {Nat.add(n,B.high(w,_)) == n : Nat}
  %Equal.sym(Nat,B.high(w,B.low(w,p)),0n,high_low(w,p)) : {Nat.add(n,_) == n : Nat}
  A.right_zero(n)

# Bytes read in two parts.
def cons(+h: Nat, t: List<&2,Nat>) -> {E.decode(h <> t) == B.join(8n,h,E.decode(t)) : Nat}:
  match t:
    case Nil{}: Equal.sym(Nat,Nat.add(h,0n),h,A.right_zero(h))
    case _ <> _: {==}

def eights(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: 8n+eights(k)

def no_bits(+w: Nat) -> {B.shift(w,0n) == 0n : Nat}:
  match w:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,B.shift(k,0n),0n,no_bits(k)) : {Z.twice(_) == 0n : Nat}
      {==}

def none(+w: Nat, m: Nat) -> {0n == B.join(w,0n,E.decode(E.prefix(m,[]))) : Nat}:
  match m:
    case 0n: Equal.sym(Nat,B.shift(w,0n),0n,no_bits(w))
    case 1n+_: Equal.sym(Nat,B.shift(w,0n),0n,no_bits(w))

def parts(+n: Nat, +m: Nat, +xs: List<&2,Nat>) ->
  {E.decode(E.prefix(Nat.add(n,m),xs)) == B.join(eights(n),E.decode(E.prefix(n,xs)),E.decode(E.prefix(m,E.skip(n,xs)))) : Nat}:
  match n xs:
    case 0n _: {==}
    case 1n+ +k Nil{}: none(8n+eights(k),m)
    case 1n+ +k +h <> +t:
      +lo = E.decode(E.prefix(k,t))
      +hi = E.decode(E.prefix(m,E.skip(k,t)))
      %Equal.sym(Nat,E.decode(h <> E.prefix(k,t)),B.join(8n,h,lo),cons(h,E.prefix(k,t))) :
        {E.decode(h <> E.prefix(Nat.add(k,m),t)) == B.join(8n+eights(k),_,hi) : Nat}
      %Equal.sym(Nat,B.join(8n+eights(k),B.join(8n,h,lo),hi),B.join(8n,h,B.join(eights(k),lo,hi)),B.regroup(8n,eights(k),h,lo,hi)) :
        {E.decode(h <> E.prefix(Nat.add(k,m),t)) == _ : Nat}
      %parts(k,m,t) : {E.decode(h <> E.prefix(Nat.add(k,m),t)) == B.join(8n,h,_) : Nat}
      cons(h,E.prefix(Nat.add(k,m),t))

def past(n: Nat) -> {[] == E.skip(n,[]) : List<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def skipped(a: Nat, +n: Nat, xs: List<&2,Nat>) -> {E.skip(Nat.add(a,n),xs) == E.skip(n,E.skip(a,xs)) : List<&2,Nat>}:
  match a xs:
    case 0n _: {==}
    case 1n+_ Nil{}: past(n)
    case 1n+k _ <> t: skipped(k,n,t)

def loaded(a: F.Access) -> Nat:
  match a:
    case F.Loaded{x}: x
    case _: 0n

def Trapped(a: F.Access) -> Type:
  match a:
    case F.Trapped{}: Unit
    case _: Empty

# What a load of width w read, and that it lay in memory.
def seen(b: Bool, +x: Nat, +y: Nat, ok: {Bool.pick(F.Access,b,F.Loaded{x},F.Trapped{}) == F.Loaded{y} : F.Access}) -> {x == y : Nat}:
  match b:
    case True{}: %ok : {x == loaded(_) : Nat} {==}
    case False{}: Empty.absurd({x == y : Nat},%ok : Trapped(_) Unit{})

# Two words next to each other, read as one i64.
def pair(+p: Nat, +n: Nat, +at: Nat, +memory: List<&2,Nat>, +low: M.Reads(T.Four{},p,at,memory),
         +up: M.Reads(T.Four{},n,Nat.add(at,4n),memory), +inside: M.Inside(8n,at,memory)) ->
  M.Reads(T.Eight{},B.join(32n,p,n),at,memory):
  %Equal.sym(Bool,F.fits(at,8n,memory),True{},inside) :
    {Bool.pick(F.Access,_,F.Loaded{E.decode(F.bytes(at,8n,memory))},F.Trapped{}) == F.Loaded{B.join(32n,p,n)} : F.Access}
  %Equal.sym(Nat,E.decode(F.bytes(at,8n,memory)),B.join(32n,E.decode(F.bytes(at,4n,memory)),E.decode(E.prefix(4n,E.skip(4n,E.skip(at,memory))))),
    parts(4n,4n,E.skip(at,memory))) : {F.Loaded{_} == F.Loaded{B.join(32n,p,n)} : F.Access}
  %skipped(at,4n,memory) :
    {F.Loaded{B.join(32n,E.decode(F.bytes(at,4n,memory)),E.decode(E.prefix(4n,_)))} == F.Loaded{B.join(32n,p,n)} : F.Access}
  %seen(F.fits(at,4n,memory),E.decode(F.bytes(at,4n,memory)),p,low) :
    {F.Loaded{B.join(32n,E.decode(F.bytes(at,4n,memory)),E.decode(F.bytes(Nat.add(at,4n),4n,memory)))} == F.Loaded{B.join(32n,_,n)} : F.Access}
  %seen(F.fits(Nat.add(at,4n),4n,memory),E.decode(F.bytes(Nat.add(at,4n),4n,memory)),n,up) :
    {F.Loaded{B.join(32n,E.decode(F.bytes(at,4n,memory)),E.decode(F.bytes(Nat.add(at,4n),4n,memory)))} ==
     F.Loaded{B.join(32n,E.decode(F.bytes(at,4n,memory)),_)} : F.Access}
  {==}

# A row index times the stride, in w bits. The index is exact because the
# product is at least as large, unless the stride is zero.
def low_exact(+w: Nat, +x: Nat, small: Z.Below(x,Z.weight(w))) -> {B.low(w,x) == x : Nat}:
  B.recover(w,x,small)

def empty_row(i: Nat) -> {Nat.mul(i,0n) == 0n : Nat}:
  match i:
    case 0n: {==}
    case 1n+k: empty_row(k)

def by_zero(+w: Nat, a: Nat) -> {S.multiply(w,a,0n) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def one_factor(i: Nat, +q: Nat, bound: Nat, small: Z.Below(Nat.mul(i,1n+q),bound)) -> Z.Below(i,bound):
  match i bound:
    case 0n 0n: small
    case 0n 1n+_: Unit{}
    case 1n+_ 0n: small
    case 1n+ +k 1n+ +b: one_factor(k,q,b,A.second_addend(q,Nat.mul(k,1n+q),b,small))

def remainder(+w: Nat, a: Nat, +q: Nat, small: Z.Below(Nat.mul(a,1n+q),Z.weight(w))) ->
  {S.multiply(w,a,1n+q) == Nat.mul(a,1n+q) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +k: Q.exact(Z.mask(w),Nat.mul(1n+k,1n+q),small)

def under(+x: Nat, +y: Nat, +small: {Nat.is_lt(x,y) == True{} : Bool}) -> Z.Below(x,y):
  Q.below(x,y,%Equal.sym(Bool,Nat.is_lt(x,y),True{},small) : A.Truth(_)
    Unit{})

def product(+w: Nat, +i: Nat, stride: Nat, +small: {Nat.is_lt(Nat.mul(i,stride),Z.weight(w)) == True{} : Bool}) ->
  {S.multiply(w,B.low(w,i),stride) == Nat.mul(i,stride) : Nat}:
  match stride:
    case 0n:
      %Equal.sym(Nat,Nat.mul(i,0n),0n,empty_row(i)) : {S.multiply(w,B.low(w,i),0n) == _ : Nat}
      by_zero(w,B.low(w,i))
    case 1n+ +q:
      %Equal.sym(Nat,B.low(w,i),i,low_exact(w,i,one_factor(i,q,Z.weight(w),under(Nat.mul(i,1n+q),Z.weight(w),small)))) :
        {S.multiply(w,_,1n+q) == Nat.mul(i,1n+q) : Nat}
      remainder(w,i,q,under(Nat.mul(i,1n+q),Z.weight(w),small))

def same_product(i: Nat) -> {Nat.mul(i,1n) == i : Nat}:
  match i:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,Nat.mul(k,1n),k,same_product(k)) : {1n+_ == 1n+k : Nat}
      {==}

def once(+w: Nat, a: Nat, small: Z.Below(a,Z.weight(w))) -> {S.multiply(w,a,1n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,Nat.mul(k,1n),k,same_product(k)) : {Nat.mod(1n+_,Z.weight(w)) == 1n+k : Nat}
      Q.exact(Z.mask(w),1n+k,small)

def times_one(+w: Nat, +x: Nat) -> {S.multiply(w,B.low(w,x),1n) == B.low(w,x) : Nat}:
  once(w,B.low(w,x),B.low_fits(w,x))
