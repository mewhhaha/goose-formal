import Base
import ./Bits.bend as B
import ./FloatCast.bend as C
import ./Groups.bend as D
import ./Mask.bend as M
import ./MemoField.bend as F
import ./Narrowing.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z

# Skipping k least significant bits gives the quotient by 2^k, even
# when the list is shorter than k or has trailing zeroes.
def quotient(+k: Nat,+xs: List<&2,Bool>) ->
  {B.value(B.skip(k,xs)) == B.high(k,B.value(xs)) : Nat}:
  match k xs:
    case 0n bs: {==}
    case 1n+n Nil{}: Equal.sym(Nat,B.high(n,0n),0n,D.dropped(n))
    case 1n+ +n False{} <> +bs:
      %Equal.sym(Nat,B.half(Z.twice(B.value(bs))),B.value(bs),B.halve(B.value(bs))) :
        {B.value(B.skip(n,bs)) == B.high(n,_) : Nat}
      quotient(n,bs)
    case 1n+ +n True{} <> +bs:
      %Equal.sym(Nat,B.half(1n+Z.twice(B.value(bs))),B.value(bs),M.next(B.value(bs))) :
        {B.value(B.skip(n,bs)) == B.high(n,_) : Nat}
      quotient(n,bs)

def swap(x: Nat,y: Nat) -> {Nat.is_eq(x,y) == Nat.is_eq(y,x) : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: {==}
    case 1n+i 1n+j: swap(i,j)

# The checked cast makes the same decision on either representation.
def fits(+k: Nat,+xs: List<&2,Bool>) ->
  {S.unsigned_fits(k,S.Good{S.Flags{xs}}) == S.unsigned_fits(k,S.word(B.value(xs))) : Bool}:
  %Equal.sym(Bool,B.matches(B.skip(k,xs),0n),Nat.is_eq(0n,B.value(B.skip(k,xs))),
    B.matches_value(B.skip(k,xs),0n)) : {_ == Bool.not(Z.high(k,B.value(xs))) : Bool}
  %Equal.sym(Nat,B.value(B.skip(k,xs)),B.high(k,B.value(xs)),quotient(k,xs)) :
    {Nat.is_eq(0n,_) == Bool.not(Z.high(k,B.value(xs))) : Bool}
  %Equal.sym(Bool,Bool.not(Z.high(k,B.value(xs))),Nat.is_eq(B.high(k,B.value(xs)),0n),
    D.below(k,B.value(xs))) : {Nat.is_eq(0n,B.high(k,B.value(xs))) == _ : Bool}
  swap(0n,B.high(k,B.value(xs)))

# A range guard commutes with taking the low k bits, even when it fails.
def distribute(ok: Bool,+k: Nat,+x: Nat) ->
  {S.within(ok,S.word(B.low(k,x))) ==
   S.apply(~S.narrow,S.word(k),S.within(ok,S.word(x))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def low(+n: Nat,+xs: List<&2,Bool>) ->
  {B.low(n,B.value(xs)) == B.value(B.truncate(n,xs)) : Nat}:
  Equal.cong(List<&2,Bool>,Nat,bs => B.value(bs),
    B.digits(n,B.value(xs)),B.truncate(n,xs),F.again(n,xs))

# The untruncated high bits decide the guard. If it holds, truncation
# keeps the entire magnitude. If it fails, both representations fault.
def guarded(+k: Nat,+xs: List<&2,Bool>) ->
  {S.within(S.unsigned_fits(k,S.Good{S.Flags{xs}}),S.word(B.value(B.truncate(k,xs)))) ==
   S.checked_narrow(S.Word{k},S.Word{B.value(xs)}) : S.Value}:
  +x = B.value(xs)
  +ok = Bool.not(Z.high(k,x))
  %Equal.sym(Bool,S.unsigned_fits(k,S.Good{S.Flags{xs}}),ok,fits(k,xs)) :
    {S.within(_,S.word(B.value(B.truncate(k,xs)))) == S.within(ok,S.word(x)) : S.Value}
  %low(k,xs) :
    {S.within(ok,S.word(_)) == S.within(ok,S.word(x)) : S.Value}
  Equal.trans(S.Value,S.within(ok,S.word(B.low(k,x))),
    S.apply(~S.narrow,S.word(k),S.within(ok,S.word(x))),S.within(ok,S.word(x)),
    distribute(ok,k,x),N.limit(ok,k,x,Equal.sym(Bool,ok,Nat.is_lt(x,Z.weight(k)),Z.within(k,x))))

def byte(+xs: List<&2,Bool>) ->
  {S.checked_narrow(S.Word{8n},S.Flags{xs}) == S.checked_narrow(S.Word{8n},S.Word{B.value(xs)}) : S.Value}:
  guarded(8n,xs)

def blank(+n: Nat) -> {B.value(B.truncate(n,Nil{})) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %B.padded(k) : {Z.twice(_) == 0n : Nat}
      {==}

# The low halfword contains exactly one set bit. Its numeric value is
# unchanged by the zero high bits of an i32 constant.
def singleton(+k: Nat,+padding: Nat) ->
  {B.value(B.zeros(k,True{} <> B.zeros(padding,Nil{}))) == Z.weight(k) : Nat}:
  +high = B.zeros(padding,Nil{})
  %Equal.sym(Nat,B.value(B.zeros(k,True{} <> high)),B.shift(k,B.value(True{} <> high)),
    B.shifted(k,True{} <> high)) : {_ == Z.weight(k) : Nat}
  %B.padded(padding) : {B.shift(k,1n+Z.twice(_)) == Z.weight(k) : Nat}
  B.unit_weight(k)

# Zero extension preserves the value, even for an empty bit list.
def extend(+xs: List<&2,Bool>,+more: Nat) ->
  {B.value(B.truncate(Nat.add(B.width(xs),more),xs)) == B.value(xs) : Nat}:
  match xs:
    case Nil{}: blank(more)
    case False{} <> +tail:
      %extend(tail,more) :
        {Z.twice(B.value(B.truncate(Nat.add(B.width(tail),more),tail))) == Z.twice(_) : Nat}
      {==}
    case True{} <> +tail:
      %extend(tail,more) :
        {1n+Z.twice(B.value(B.truncate(Nat.add(B.width(tail),more),tail))) == 1n+Z.twice(_) : Nat}
      {==}

def half_value(+xs: List<&2,Bool>) ->
  {B.value(B.truncate(32n,B.truncate(16n,xs))) == B.value(B.truncate(16n,xs)) : Nat}:
  +low = B.truncate(16n,xs)
  %C.truncate_width(16n,xs) :
    {B.value(B.truncate(Nat.add(_,16n),low)) == B.value(low) : Nat}
  extend(low,16n)

def half_result(small: Bool,+xs: List<&2,Bool>) ->
  {S.decoded(S.half_result(small,B.truncate(16n,xs))) == S.word(B.value(B.truncate(16n,xs))) : S.Value}:
  match small:
    case True{}: {==}
    case False{}:
      Equal.cong(Nat,S.Value,v => S.word(v),B.value(B.truncate(32n,B.truncate(16n,xs))),
        B.value(B.truncate(16n,xs)),half_value(xs))

def half_pattern(+xs: List<&2,Bool>) ->
  {S.decoded(S.half_pattern(xs)) == S.word(B.value(B.truncate(16n,xs))) : S.Value}:
  half_result(B.matches(B.skip(8n,B.truncate(16n,xs)),0n),xs)

def decode(ok: Bool,value: S.Value,x: Nat,same: {S.decoded(value) == S.word(x) : S.Value}) ->
  {S.decoded(S.within(ok,value)) == S.within(ok,S.word(x)) : S.Value}:
  match ok:
    case True{}: same
    case False{}: {==}

# Retaining the bits of a larger halfword must preserve the exact numeric
# value and the guard on the original, potentially much wider, bit list.
def half(+xs: List<&2,Bool>) ->
  {S.decoded(S.checked_narrow(S.Word{16n},S.Flags{xs})) == S.checked_narrow(S.Word{16n},S.Word{B.value(xs)}) : S.Value}:
  +ok = S.unsigned_fits(16n,S.Good{S.Flags{xs}})
  +low = B.value(B.truncate(16n,xs))
  Equal.trans(S.Value,S.decoded(S.within(ok,S.half_pattern(xs))),S.within(ok,S.word(low)),
    S.checked_narrow(S.Word{16n},S.Word{B.value(xs)}),
    decode(ok,S.half_pattern(xs),low,half_pattern(xs)),guarded(16n,xs))
