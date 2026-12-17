import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./PackedMemo.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TwoBits.bend as T

# An intermediate word is converted back to bits before the next
# instruction. Truncation includes zero padding when the list is short.
def zero(n: Nat) -> {B.digits(n,0n) == B.zeros(n,Nil{}) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++k:
      %zero(k) : {B.digits(1n+k,0n) == False{} <> _ : List<&2,Bool>}
      {==}

def again(+n: Nat, +xs: List<&2,Bool>) ->
  {B.digits(n,B.value(xs)) == B.truncate(n,xs) : List<&2,Bool>}:
  match n xs:
    case 0n _: {==}
    case 1n+k Nil{}: zero(1n+k)
    case 1n++k False{} <> +rest:
      +v = B.value(rest)
      %B.even(v) : {B.digits(1n+k,Z.twice(v)) == _ <> B.truncate(k,rest) : List<&2,Bool>}
      %again(k,rest) : {B.digits(1n+k,Z.twice(v)) == B.odd(Z.twice(v)) <> _ : List<&2,Bool>}
      %B.halve(v) :
        {B.digits(1n+k,Z.twice(v)) == B.odd(Z.twice(v)) <> B.digits(k,_) : List<&2,Bool>}
      {==}
    case 1n++k True{} <> +rest:
      +v = B.value(rest)
      %M.one(v) : {B.digits(1n+k,1n+Z.twice(v)) == _ <> B.truncate(k,rest) : List<&2,Bool>}
      %again(k,rest) : {B.digits(1n+k,1n+Z.twice(v)) == B.odd(1n+Z.twice(v)) <> _ : List<&2,Bool>}
      %M.next(v) :
        {B.digits(1n+k,1n+Z.twice(v)) == B.odd(1n+Z.twice(v)) <> B.digits(k,_) : List<&2,Bool>}
      {==}

def ones(+n: Nat) -> {B.digits(n,Z.mask(n)) == T.ones(n) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++k:
      +v = Z.mask(k)
      %M.one(v) : {B.digits(1n+k,1n+Z.twice(v)) == _ <> T.ones(k) : List<&2,Bool>}
      %ones(k) : {B.digits(1n+k,1n+Z.twice(v)) == B.odd(1n+Z.twice(v)) <> _ : List<&2,Bool>}
      %M.next(v) :
        {B.digits(1n+k,1n+Z.twice(v)) == B.odd(1n+Z.twice(v)) <> B.digits(k,_) : List<&2,Bool>}
      {==}

def flip(+a: Bool, +b: Bool) -> {Bool.xor(b,a) == Bool.xor(a,b) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def xor(+n: Nat, +x: Nat, +y: Nat) ->
  {B.exclusive_bits(n,x,y) == B.value(B.xor(B.digits(n,x),B.digits(n,y))) : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      +a = B.odd(x)
      +b = B.odd(y)
      +tail = B.xor(B.digits(k,B.half(x)),B.digits(k,B.half(y)))
      +word = B.exclusive_bits(1n+k,x,y)
      %Equal.sym(Nat,B.value(Bool.xor(a,b) <> tail),B.push(Bool.xor(a,b),B.value(tail)),
        B.prepend(Bool.xor(a,b),tail)) : {word == _ : Nat}
      %flip(a,b) : {word == B.push(_,B.value(tail)) : Nat}
      %xor(k,B.half(x),B.half(y)) : {word == B.push(Bool.xor(b,a),_) : Nat}
      {==}

def exclusive(+n: Nat, +x: Nat, +y: Nat) ->
  {B.exclusive(n,x,y) == B.value(B.xor(B.digits(n,x),B.digits(n,y))) : Nat}:
  match y:
    case 0n: xor(n,x,0n)
    case 1n+t: xor(n,x,1n+t)

def invert(+n: Nat, +x: Nat) ->
  {B.digits(n,B.exclusive(n,x,Z.mask(n))) == B.truncate(n,B.xor(B.digits(n,x),T.ones(n))) : List<&2,Bool>}:
  +ys = B.xor(B.digits(n,x),B.digits(n,Z.mask(n)))
  %ones(n) :
    {B.digits(n,B.exclusive(n,x,Z.mask(n))) == B.truncate(n,B.xor(B.digits(n,x),_)) : List<&2,Bool>}
  %Equal.sym(Nat,B.exclusive(n,x,Z.mask(n)),B.value(ys),exclusive(n,x,Z.mask(n))) :
    {B.digits(n,_) == B.truncate(n,ys) : List<&2,Bool>}
  again(n,ys)

def kept(+n: Nat, +old: Nat, +x: Nat) ->
  {B.digits(n,B.masked(n,old,B.exclusive(n,x,Z.mask(n)))) ==
   B.truncate(n,B.intersect(B.digits(n,old),B.truncate(n,B.xor(B.digits(n,x),T.ones(n))))) : List<&2,Bool>}:
  +m = B.exclusive(n,x,Z.mask(n))
  +ys = B.intersect(B.digits(n,old),B.digits(n,m))
  %invert(n,x) : {B.digits(n,B.masked(n,old,m)) == B.truncate(n,B.intersect(B.digits(n,old),_)) : List<&2,Bool>}
  %Equal.sym(Nat,B.masked(n,old,m),B.value(ys),B.and_digits(n,old,m)) :
    {B.digits(n,_) == B.truncate(n,ys) : List<&2,Bool>}
  again(n,ys)

def assembled(+n: Nat, +old: Nat, +x: Nat, +y: Nat) ->
  {B.word_or(n,B.masked(n,old,B.exclusive(n,x,Z.mask(n))),y) ==
   B.value(T.mix(n,old,B.digits(n,x),B.digits(n,y))) : Nat}:
  +m = B.masked(n,old,B.exclusive(n,x,Z.mask(n)))
  %kept(n,old,x) : {B.word_or(n,m,y) == B.value(B.union(_,B.digits(n,y))) : Nat}
  B.word_or_bits(n,m,y)

# Never normalize the all-ones operand as a unary numeral.
def negative(+k: Nat, +x: Nat) ->
  {B.xor_negative(x,k) == B.exclusive(64n,x,B.shift(k,Z.mask(Nat.sub(64n,k)))) : Nat}:
  B.xor_boundary(x,k)

def all(+n: Nat, +x: Nat) ->
  {B.exclusive(64n,x,B.shift(0n,Z.mask(n))) == B.exclusive(64n,x,Z.mask(n)) : Nat}:
  {==}

def complement(+x: Nat) ->
  {B.xor_negative(x,0n) == B.exclusive(64n,x,Z.mask(64n)) : Nat}:
  %Equal.sym(Nat,B.xor_negative(x,0n),B.exclusive(64n,x,B.shift(0n,Z.mask(Nat.sub(64n,0n)))),negative(0n,x)) :
    {_ == B.exclusive(64n,x,Z.mask(64n)) : Nat}
  %Equal.sym(Nat,Nat.sub(64n,0n),64n,{==}) :
    {B.exclusive(64n,x,B.shift(0n,Z.mask(_))) == B.exclusive(64n,x,Z.mask(64n)) : Nat}
  all(64n,x)

def shifted(+old: Nat, +x: Nat, +y: Nat) ->
  {B.word_or(64n,B.masked(64n,old,B.xor_negative(x,0n)),y) ==
   B.value(T.mix(64n,old,B.digits(64n,x),B.digits(64n,y))) : Nat}:
  %Equal.sym(Nat,B.xor_negative(x,0n),B.exclusive(64n,x,Z.mask(64n)),complement(x)) :
    {B.word_or(64n,B.masked(64n,old,_),y) == B.value(T.mix(64n,old,B.digits(64n,x),B.digits(64n,y))) : Nat}
  assembled(64n,old,x,y)

# The compound operation used by the source and instruction interpreters
# agrees with a separate 64-bit complement and bitwise AND.
def without(+n: Nat, +old: Nat, +x: Nat) ->
  {B.and_not(n,old,x) == B.masked(n,old,B.exclusive(n,x,Z.mask(n))) : Nat}:
  +m = B.exclusive(n,x,Z.mask(n))
  %Equal.sym(Nat,B.and_not(n,old,x),B.cleared(n,old,x),B.and_not_bits(n,old,x)) :
    {_ == B.masked(n,old,m) : Nat}
  %invert(n,x) :
    {B.value(B.intersect(B.digits(n,old),_)) == B.masked(n,old,m) : Nat}
  Equal.sym(Nat,B.masked(n,old,m),B.value(B.intersect(B.digits(n,old),B.digits(n,m))),
    B.and_digits(n,old,m))

def clear(+old: Nat, +x: Nat) ->
  {B.and_not(64n,old,x) == B.masked(64n,old,B.xor_negative(x,0n)) : Nat}:
  %Equal.sym(Nat,B.xor_negative(x,0n),B.exclusive(64n,x,Z.mask(64n)),complement(x)) :
    {B.and_not(64n,old,x) == B.masked(64n,old,_) : Nat}
  without(64n,old,x)

# This also describes raw writes with a payload wider than two bits.
law exact:
  for +old: Nat
  for +k: Nat
  for +bits: Nat
  {P.combine(old,k,bits) == B.value(T.patch(64n,k,old,bits)) : Nat}

def exact(old,k,bits):
  +old = old
  +k = k
  +bits = bits
  %T.faithful(64n,k,old,bits) : {P.combine(old,k,bits) == B.value(_) : Nat}
  %Equal.sym(Nat,B.and_not(64n,old,P.left(3n,k)),B.masked(64n,old,B.xor_negative(P.left(3n,k),0n)),
    clear(old,P.left(3n,k))) :
    {B.word_or(64n,_,P.left(bits,k)) == B.value(T.raw(64n,k,old,bits)) : Nat}
  shifted(old,P.left(3n,k),P.left(bits,k))

# The prefix and suffix are copied from the original base. The other
# two bits become the low bits of the payload.
def slot(+k: Nat, +extra: Nat, +old: Nat, +bits: Nat, room: {64n == Nat.add(k,2n+extra) : Nat},
         fits: Z.Below(bits,4n)) ->
  {P.combine(old,k,bits) == B.value(T.slot(k,extra,old,bits)) : Nat}:
  %Equal.sym(Nat,P.combine(old,k,bits),B.value(T.patch(64n,k,old,bits)),exact(old,k,bits)) :
    {_ == B.value(T.slot(k,extra,old,bits)) : Nat}
  %Equal.sym(Nat,64n,Nat.add(k,2n+extra),room) :
    {B.value(T.patch(_,k,old,bits)) == B.value(T.slot(k,extra,old,bits)) : Nat}
  %T.frame(k,extra,old,bits,fits) :
    {B.value(T.patch(Nat.add(k,2n+extra),k,old,bits)) == B.value(_) : Nat}
  {==}

def fits(+v: Bool) -> Z.Below(P.payload(v),4n):
  match v:
    case True{}: Unit{}
    case False{}: Unit{}

def original(+old: Nat, +tag: Nat) -> Nat:
  P.base(Nat.is_ne(S.signed_shift(old,16n),tag),old,tag)

def selected(+old: Nat, +tag: Nat, +count: Nat, +v: Bool, +extra: Nat) -> Nat:
  B.value(T.slot(B.low(6n,count),extra,original(old,tag),P.payload(v)))

def predicate(+old: Nat, +tag: Nat, +count: Nat, +v: Bool, +extra: Nat,
              room: {64n == Nat.add(B.low(6n,count),2n+extra) : Nat}) ->
  {P.packed(old,tag,count,P.payload(v)) == selected(old,tag,count,v,extra) : Nat}:
  slot(B.low(6n,count),extra,original(old,tag),P.payload(v),room,fits(v))

def answer(xs: List<&2,List<&2,Nat>>, i: Nat, v: Bool, memo: Nat) -> S.Atom:
  S.Pair{S.Bit{v},S.Field{5n,S.Table{S.replaced(xs,i,23n,memo)},S.EmptyRecord{}}}

def framed(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +v: Bool, extra: Nat) -> S.Atom:
  answer(xs,i,v,selected(P.prior(xs,i),S.sum(64n,i,1n),S.sum(64n,p,p),v,extra))

def isolated(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +v: Bool, +extra: Nat,
             room: {64n == Nat.add(B.low(6n,S.sum(64n,p,p)),2n+extra) : Nat}) ->
  {P.set(v,xs,i,p,False{}) == framed(xs,i,p,v,extra) : S.Atom}:
  %predicate(P.prior(xs,i),S.sum(64n,i,1n),S.sum(64n,p,p),v,extra,room) :
    {P.set(v,xs,i,p,False{}) == answer(xs,i,v,_) : S.Atom}
  {==}

def offset(+p: Nat) -> Nat:
  B.low(6n,S.sum(64n,S.bits64(p),S.bits64(p)))
