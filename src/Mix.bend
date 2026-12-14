import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Hash.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z

# An existing hash can be mixed into one scaled word before the final
# XOR. Discard the last bit to obtain a nonnegative key.
def key(+n: Nat, bits: List<&2,Bool>, s: Nat, x: Nat, base: Nat) -> Nat:
  B.half(H.finish(n,s,H.xor(n,K.scale(n,bits,x),base)))

def half(+n: Nat, +s: Nat, +x: Nat, +a: Nat, ok: {x == a : Nat}) ->
  {S.word(B.high(1n,K.shift_xor(n,s,x))) == S.word(B.half(H.finish(n,s,a))) : S.Value}:
  %K.spread(n,s,x,a,ok) : {S.word(B.high(1n,K.shift_xor(n,s,x))) == S.word(B.half(_)) : S.Value}
  {==}

def key_value(+n: Nat, +bits: List<&2,Bool>, +s: Nat, +x: Nat, +base: Nat) ->
  {S.word(B.high(1n,K.shift_xor(n,s,B.exclusive(n,S.by_literal(n,x,bits),base)))) ==
   S.word(key(n,bits,s,x,base)) : S.Value}:
  +a = S.by_literal(n,x,bits)
  +b = K.scale(n,bits,x)
  half(n,s,B.exclusive(n,a,base),H.xor(n,b,base),K.combined(n,a,base,b,base,K.scaled(n,bits,x),{==}))

# A sequence of lifetime or type components uses the same multiplier
# and shift for every step. Only the very last result is halved.
def fold(xs: List<&2,Nat>, +n: Nat, +prime: Nat, +shift: Nat, h: Nat) -> Nat:
  match xs:
    case Nil{}:
      h
    case x <> tail:
      fold(tail,n,prime,shift,H.finish(n,shift,H.mix(n,prime,h,x)))

def raw(xs: List<&2,Nat>, +n: Nat, +bits: List<&2,Bool>, +shift: Nat, h: Nat) -> Nat:
  match xs:
    case Nil{}:
      h
    case x <> tail:
      raw(tail,n,bits,shift,H.shifted(n,bits,shift,h,x))

law steps:
  for +xs: List<&2,Nat>
  for +n: Nat
  for +bits: List<&2,Bool>
  for +shift: Nat
  for +h: Nat
  {raw(xs,n,bits,shift,h) == fold(xs,n,B.value(bits),shift,h) : Nat}

def steps(xs,n,bits,shift,h):
  match xs:
    case Nil{}:
      {==}
    case +x <> +tail:
      +n = n
      +bits = bits
      +shift = shift
      +h = h
      %H.mixed(n,bits,shift,h,x) :
        {raw(x <> tail,n,bits,shift,h) == fold(tail,n,B.value(bits),shift,_) : Nat}
      steps(tail,n,bits,shift,H.shifted(n,bits,shift,h,x))

def bound(rest: List<&2,Nat>, +k: Nat, +prime: Nat, +s: Nat, h: Nat, x: Nat) ->
  Z.Below(B.half(fold(x <> rest,1n+k,prime,s,h)),Z.weight(k)):
  match rest:
    case Nil{}:
      H.reduced(k,s,H.mix(1n+k,prime,h,x))
    case y <> t:
      bound(t,k,prime,s,H.finish(1n+k,s,H.mix(1n+k,prime,h,x)),y)

def result(+k: Nat, a: Nat, +b: Nat, same: {a == b : Nat}, ok: Z.Below(B.half(b),Z.weight(k))) ->
  {S.checked_signed(S.Exact{},k,S.word(B.high(1n,a))) == S.word(B.half(b)) : S.Value}:
  %Equal.sym(Nat,a,b,same) :
    {S.checked_signed(S.Exact{},k,S.word(B.high(1n,_))) == S.word(B.half(b)) : S.Value}
  K.accept(k,B.half(b),ok)

law finished:
  for +k: Nat
  for +bits: List<&2,Bool>
  for +s: Nat
  for +h: Nat
  for +x: Nat
  for +rest: List<&2,Nat>
  {S.checked_signed(S.Exact{},k,S.word(B.high(1n,raw(x <> rest,1n+k,bits,s,h)))) ==
   S.word(B.half(fold(x <> rest,1n+k,B.value(bits),s,h))) : S.Value}

def finished(k,bits,s,h,x,rest):
  +k = k
  +bits = bits
  +s = s
  +h = h
  +x = x
  +rest = rest
  +n : Nat = 1n+k
  +items : List<&2,Nat> = x <> rest
  result(k,raw(items,n,bits,s,h),fold(items,n,B.value(bits),s,h),
    steps(items,n,bits,s,h),bound(rest,k,B.value(bits),s,h,x))

# Handle a compact initial pattern before the ordinary word rounds.
def start(+n: Nat, bits: List<&2,Bool>, s: Nat, seed: List<&2,Bool>, x: Nat) -> Nat:
  K.shift_xor(n,s,S.by_literal(n,S.seeded(n,seed,x),bits))

def start_step(+n: Nat, +bits: List<&2,Bool>, +s: Nat, +seed: List<&2,Bool>, +x: Nat) ->
  {start(n,bits,s,seed,x) == H.shifted(n,bits,s,B.value(seed),x) : Nat}:
  %H.seeded(n,seed,x) : {start(n,bits,s,seed,x) == K.shift_xor(n,s,S.by_literal(n,_,bits)) : Nat}
  {==}

law from_seed:
  for +k: Nat
  for +bits: List<&2,Bool>
  for +s: Nat
  for +seed: List<&2,Bool>
  for +x: Nat
  for +rest: List<&2,Nat>
  {S.checked_signed(S.Exact{},k,
     S.word(B.high(1n,raw(rest,1n+k,bits,s,start(1n+k,bits,s,seed,x))))) ==
   S.word(B.half(fold(x <> rest,1n+k,B.value(bits),s,B.value(seed)))) : S.Value}

def from_seed(k,bits,s,seed,x,rest):
  +k = k
  +bits = bits
  +s = s
  +seed = seed
  +x = x
  +rest = rest
  +n : Nat = 1n+k
  +h = B.value(seed)
  %Equal.sym(Nat,start(n,bits,s,seed,x),H.shifted(n,bits,s,h,x),start_step(n,bits,s,seed,x)) :
    {S.checked_signed(S.Exact{},k,S.word(B.high(1n,raw(rest,n,bits,s,_)))) ==
     S.word(B.half(fold(x <> rest,n,B.value(bits),s,h))) : S.Value}
  finished(k,bits,s,h,x,rest)
