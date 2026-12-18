import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Groups.bend as F

# The magnitude of a negative two's complement word is -1 minus
# its signed value. Flip exactly the supplied digits, low bit first.
def flip(+s: Bool, +b: Bool) -> Bool:
  Bool.pick(Bool,s,Bool.not(b),b)

def magnitude(+s: Bool, bits: List<&2,Bool>) -> Nat:
  match bits:
    case Nil{}: 0n
    case b <> rest: B.push(flip(s,b),magnitude(s,rest))

def empty(s: Bool) -> {flip(s,False{}) == s : Bool}:
  match s:
    case True{}: {==}
    case False{}: {==}

def twice(+s: Bool,+b: Bool) -> {flip(s,flip(s,b)) == b : Bool}:
  match s b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def skipped(n: Nat,+s: Bool,+bits: List<&2,Bool>) ->
  {magnitude(s,B.skip(n,bits)) == B.high(n,magnitude(s,bits)) : Nat}:
  match n bits:
    case 0n rest: {==}
    case 1n++k Nil{}: Equal.sym(Nat,B.high(1n+k,0n),0n,F.dropped(1n+k))
    case 1n++k +b <> +rest:
      +x = magnitude(s,rest)
      %Equal.sym(Nat,B.half(B.push(flip(s,b),x)),x,M.rest(flip(s,b),x)) :
        {magnitude(s,B.skip(k,rest)) == B.high(k,_) : Nat}
      skipped(k,s,rest)

def zero(b: Bool, x: Nat) ->
  {Bool.and(Bool.not(b),Nat.is_eq(x,0n)) == Nat.is_eq(B.push(b,x),0n) : Bool}:
  match b x:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+i: {==}

def first(s: Bool,bits: List<&2,Bool>) ->
  {Bool.and(s,Nat.is_eq(magnitude(s,bits),0n)) == Nat.is_eq(B.push(flip(s,True{}),magnitude(s,bits)),0n) : Bool}:
  match s:
    case True{}: zero(False{},magnitude(True{},bits))
    case False{}: zero(True{},magnitude(False{},bits))

def uniform(+s: Bool,bits: List<&2,Bool>) ->
  {B.uniform(s,bits) == Nat.is_eq(magnitude(s,bits),0n) : Bool}:
  match bits:
    case Nil{}: {==}
    case True{} <> +rest:
      %Equal.sym(Bool,B.uniform(s,rest),Nat.is_eq(magnitude(s,rest),0n),uniform(s,rest)) :
        {Bool.and(s,_) == Nat.is_eq(B.push(flip(s,True{}),magnitude(s,rest)),0n) : Bool}
      first(s,rest)
    case False{} <> +rest:
      %Equal.sym(Bool,B.uniform(s,rest),Nat.is_eq(magnitude(s,rest),0n),uniform(s,rest)) :
        {Bool.and(Bool.not(s),_) == Nat.is_eq(B.push(flip(s,False{}),magnitude(s,rest)),0n) : Bool}
      %empty(s) : {Bool.and(Bool.not(_),Nat.is_eq(magnitude(s,rest),0n)) ==
                    Nat.is_eq(B.push(flip(s,False{}),magnitude(s,rest)),0n) : Bool}
      zero(flip(s,False{}),magnitude(s,rest))

def digit(+n: Nat,+s: Bool,+b: Bool,+x: Nat) ->
  {S.leb_word(1n+n,s,B.push(b,x)) == B.push(flip(s,b),S.leb_word(n,s,x)) : Nat}:
  %Equal.sym(Bool,B.odd(B.push(b,x)),b,M.low_bit(b,x)) :
    {B.push(flip(s,_),S.leb_word(n,s,B.half(B.push(b,x)))) == B.push(flip(s,b),S.leb_word(n,s,x)) : Nat}
  %Equal.sym(Nat,B.half(B.push(b,x)),x,M.rest(b,x)) :
    {B.push(flip(s,b),S.leb_word(n,s,_)) == B.push(flip(s,b),S.leb_word(n,s,x)) : Nat}
  {==}

def group(n: Nat,+s: Bool,+bits: List<&2,Bool>) ->
  {B.value(B.pad(n,s,bits)) == S.leb_word(n,s,magnitude(s,bits)) : Nat}:
  match n bits:
    case 0n _: {==}
    case 1n++k Nil{}:
      %Equal.sym(Nat,B.value(s <> B.pad(k,s,Nil{})),B.push(s,B.value(B.pad(k,s,Nil{}))),B.prepend(s,B.pad(k,s,Nil{}))) :
        {_ == S.leb_word(1n+k,s,0n) : Nat}
      %empty(s) : {B.push(_,B.value(B.pad(k,s,Nil{}))) == S.leb_word(1n+k,s,0n) : Nat}
      %Equal.sym(Nat,B.value(B.pad(k,s,Nil{})),S.leb_word(k,s,0n),group(k,s,Nil{})) :
        {B.push(flip(s,False{}),_) == S.leb_word(1n+k,s,0n) : Nat}
      {==}
    case 1n++k +b <> +rest:
      +x = magnitude(s,rest)
      %Equal.sym(Nat,B.value(b <> B.pad(k,s,rest)),B.push(b,B.value(B.pad(k,s,rest))),B.prepend(b,B.pad(k,s,rest))) :
        {_ == S.leb_word(1n+k,s,B.push(flip(s,b),x)) : Nat}
      %Equal.sym(Nat,S.leb_word(1n+k,s,B.push(flip(s,b),x)),B.push(flip(s,flip(s,b)),S.leb_word(k,s,x)),
                 digit(k,s,flip(s,b),x)) : {B.push(b,B.value(B.pad(k,s,rest))) == _ : Nat}
      %twice(s,b) : {B.push(_,B.value(B.pad(k,s,rest))) == B.push(flip(s,flip(s,b)),S.leb_word(k,s,x)) : Nat}
      %group(k,s,rest) : {B.push(flip(s,flip(s,b)),B.value(B.pad(k,s,rest))) == B.push(flip(s,flip(s,b)),_) : Nat}
      {==}

def ending(+s: Bool,+bits: List<&2,Bool>) ->
  {B.uniform(s,B.skip(6n,bits)) == Nat.is_eq(B.high(6n,magnitude(s,bits)),0n) : Bool}:
  %skipped(6n,s,bits) : {B.uniform(s,B.skip(6n,bits)) == Nat.is_eq(_,0n) : Bool}
  uniform(s,B.skip(6n,bits))

def done(+byte: Nat,+high: Nat,+tail: List<&2,Nat>) ->
  {Bool.pick(List<&2,Nat>,Nat.is_eq(high,0n),[byte],(128n+byte) <> tail) ==
   S.group_byte(byte,high,tail) : List<&2,Nat>}:
  match high:
    case 0n: {==}
    case 1n+n: {==}

def step(+n: Nat,+s: Bool,+bits: List<&2,Bool>) ->
  {B.groups(n,s,bits) == S.group_tail(n,6n,s,magnitude(s,bits)) : List<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +x = magnitude(s,bits)
      +byte = B.payload(s,bits)
      +last = B.high(6n,x)
      +tail = B.groups(k,s,B.skip(7n,bits))
      %group(7n,s,bits) :
        {B.groups(1n+k,s,bits) == S.group_byte(_,last,S.group_tail(k,6n,s,B.high(7n,x))) : List<&2,Nat>}
      %skipped(7n,s,bits) :
        {B.groups(1n+k,s,bits) == S.group_byte(byte,last,S.group_tail(k,6n,s,_)) : List<&2,Nat>}
      %step(k,s,B.skip(7n,bits)) :
        {B.groups(1n+k,s,bits) == S.group_byte(byte,last,_) : List<&2,Nat>}
      %Equal.sym(Bool,B.uniform(s,B.skip(6n,bits)),Nat.is_eq(last,0n),ending(s,bits)) :
        {Bool.pick(List<&2,Nat>,_,[byte],(128n+byte) <> tail) == S.group_byte(byte,last,tail) : List<&2,Nat>}
      done(byte,last,tail)

def bit(n: Nat,bits: List<&2,Bool>) ->
  {B.at(n,bits) == B.test(n,B.value(bits)) : Bool}:
  match n bits:
    case +k Nil{}:
      %Equal.sym(Nat,B.high(k,0n),0n,F.dropped(k)) : {False{} == B.odd(_) : Bool}
      {==}
    case 0n +b <> +rest:
      %Equal.sym(Nat,B.value(b <> rest),B.push(b,B.value(rest)),B.prepend(b,rest)) : {b == B.odd(_) : Bool}
      Equal.sym(Bool,B.odd(B.push(b,B.value(rest))),b,M.low_bit(b,B.value(rest)))
    case 1n++k +b <> +rest:
      %Equal.sym(Nat,B.value(b <> rest),B.push(b,B.value(rest)),B.prepend(b,rest)) :
        {B.at(k,rest) == B.test(1n+k,_) : Bool}
      %Equal.sym(Nat,B.half(B.push(b,B.value(rest))),B.value(rest),M.rest(b,B.value(rest))) :
        {B.at(k,rest) == B.test(k,_) : Bool}
      bit(k,rest)

def missing(n: Nat) -> {B.zeros(n,Nil{}) == B.truncate(n,Nil{}) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def digits(n: Nat,+s: Bool,bits: List<&2,Bool>) ->
  {magnitude(s,B.truncate(n,bits)) == S.leb_word(n,s,B.value(bits)) : Nat}:
  match n bits:
    case 0n _: {==}
    case 1n++k Nil{}:
      %digits(k,s,Nil{}) :
        {magnitude(s,B.truncate(1n+k,Nil{})) == B.push(flip(s,False{}),_) : Nat}
      %missing(k) : {magnitude(s,B.truncate(1n+k,Nil{})) == B.push(flip(s,False{}),magnitude(s,_)) : Nat}
      {==}
    case 1n++k +b <> +rest:
      %Equal.sym(Nat,magnitude(s,B.truncate(k,rest)),S.leb_word(k,s,B.value(rest)),digits(k,s,rest)) :
        {B.push(flip(s,b),_) == S.leb_word(1n+k,s,B.value(b <> rest)) : Nat}
      %Equal.sym(Nat,B.value(b <> rest),B.push(b,B.value(rest)),B.prepend(b,rest)) :
        {B.push(flip(s,b),S.leb_word(k,s,B.value(rest))) == S.leb_word(1n+k,s,_) : Nat}
      Equal.sym(Nat,S.leb_word(1n+k,s,B.push(b,B.value(rest))),
        B.push(flip(s,b),S.leb_word(k,s,B.value(rest))),digit(k,s,b,B.value(rest)))

# All inputs, including short and overlong lists. The bit view and
# the word interpreter must consume exactly the same signed groups.
law agreement:
  for +bits: List<&2,Bool>
  {B.signed_groups(bits) == S.immediate(True{},B.value(bits)) : List<&2,Nat>}

def agreement(bits):
  +bits = bits
  +sign = B.at(63n,bits)
  %bit(63n,bits) :
    {B.signed_groups(bits) == S.group_tail(10n,6n,_,S.leb_word(64n,_,B.value(bits))) : List<&2,Nat>}
  %digits(64n,sign,bits) :
    {B.signed_groups(bits) == S.group_tail(10n,6n,sign,_) : List<&2,Nat>}
  step(10n,sign,B.truncate(64n,bits))
