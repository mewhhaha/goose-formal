import Base
import ./Bits.bend as B
import ./Bounds.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z

# Narrowing a binary64 value never produces a NaN. A rounding carry
# reaches the exponent only after clearing the whole fraction.

def Zero(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+_: Empty

def nonzero(-n: Nat,e: {0n == 1n+n : Nat}) -> Empty:
  %e : Zero(_)
  Unit{}

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def down(-a: Nat,-b: Nat,e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  %e : {a == pred(_) : Nat}
  {==}

def and_false(a: Bool) -> {Bool.and(a,False{}) == False{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def odd_even(x: Nat) -> {B.odd(Z.twice(x)) == False{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+i: odd_even(i)

def odd_next(x: Nat) -> {B.odd(1n+Z.twice(x)) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+i: odd_next(i)

def half_even(x: Nat) -> {B.half(Z.twice(x)) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +i:
      %half_even(i) : {1n+B.half(Z.twice(i)) == 1n+_ : Nat}
      {==}

def half_next(x: Nat) -> {B.half(1n+Z.twice(x)) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +i:
      %half_next(i) : {1n+B.half(1n+Z.twice(i)) == 1n+_ : Nat}
      {==}

# Reading the value of a bit list returns the same list.
def reread(bits: List<&2,Bool>) -> {B.digits(B.width(bits),B.value(bits)) == bits : List<&2,Bool>}:
  match bits:
    case Nil{}: {==}
    case False{} <> +xs:
      +v = B.value(xs)
      +w = B.width(xs)
      %Equal.sym(Bool,B.odd(Z.twice(v)),False{},odd_even(v)) :
        {_ <> B.digits(w,B.half(Z.twice(v))) == False{} <> xs : List<&2,Bool>}
      %Equal.sym(Nat,B.half(Z.twice(v)),v,half_even(v)) :
        {False{} <> B.digits(w,_) == False{} <> xs : List<&2,Bool>}
      %reread(xs) : {False{} <> B.digits(w,v) == False{} <> _ : List<&2,Bool>}
      {==}
    case True{} <> +xs:
      +v = B.value(xs)
      +w = B.width(xs)
      %Equal.sym(Bool,B.odd(1n+Z.twice(v)),True{},odd_next(v)) :
        {_ <> B.digits(w,B.half(1n+Z.twice(v))) == True{} <> xs : List<&2,Bool>}
      %Equal.sym(Nat,B.half(1n+Z.twice(v)),v,half_next(v)) :
        {True{} <> B.digits(w,_) == True{} <> xs : List<&2,Bool>}
      %reread(xs) : {True{} <> B.digits(w,v) == True{} <> _ : List<&2,Bool>}
      {==}

def zeros_width(n: Nat) -> {B.width(B.zeros(n,Nil{})) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %zeros_width(k) : {1n+B.width(B.zeros(k,Nil{})) == 1n+_ : Nat}
      {==}

def truncate_width(n: Nat,bits: List<&2,Bool>) -> {B.width(B.truncate(n,bits)) == n : Nat}:
  match n bits:
    case 0n _: {==}
    case 1n+ +k Nil{}:
      %zeros_width(k) : {1n+B.width(B.zeros(k,Nil{})) == 1n+_ : Nat}
      {==}
    case 1n+ +k b <> +xs:
      %truncate_width(k,xs) : {1n+B.width(B.truncate(k,xs)) == 1n+_ : Nat}
      {==}

def carry_width(up: Bool,bits: List<&2,Bool>) -> {B.width(S.carry(up,bits)) == B.width(bits) : Nat}:
  match up bits:
    case True{} Nil{}: {==}
    case False{} Nil{}: {==}
    case False{} b <> xs: {==}
    case True{} False{} <> xs: {==}
    case True{} True{} <> +xs:
      %carry_width(True{},xs) : {1n+B.width(S.carry(True{},xs)) == 1n+_ : Nat}
      {==}

def glue_width(a: List<&2,Bool>,+b: List<&2,Bool>) ->
  {B.width(S.glue(a,b)) == Nat.add(B.width(a),B.width(b)) : Nat}:
  match a:
    case Nil{}: {==}
    case x <> +xs:
      %glue_width(xs,b) : {1n+B.width(S.glue(xs,b)) == 1n+_ : Nat}
      {==}

def whole(e: List<&2,Bool>) -> {B.truncate(B.width(e),e) == e : List<&2,Bool>}:
  match e:
    case Nil{}: {==}
    case +b <> +xs:
      %whole(xs) : {b <> B.truncate(B.width(xs),xs) == b <> _ : List<&2,Bool>}
      {==}

def above(f: List<&2,Bool>,+e: List<&2,Bool>) ->
  {B.skip(B.width(f),S.glue(f,e)) == e : List<&2,Bool>}:
  match f:
    case Nil{}: {==}
    case b <> xs: above(xs,e)

def fixed(+f: List<&2,Bool>,+e: List<&2,Bool>,+low: Bool,ok: {B.uniform(True{},e) == False{} : Bool}) ->
  {Bool.and(B.uniform(True{},B.truncate(B.width(e),B.skip(B.width(f),S.glue(f,e)))),low) == False{} : Bool}:
  %Equal.sym(List<&2,Bool>,B.skip(B.width(f),S.glue(f,e)),e,above(f,e)) :
    {Bool.and(B.uniform(True{},B.truncate(B.width(e),_)),low) == False{} : Bool}
  %Equal.sym(List<&2,Bool>,B.truncate(B.width(e),e),e,whole(e)) :
    {Bool.and(B.uniform(True{},_),low) == False{} : Bool}
  %Equal.sym(Bool,B.uniform(True{},e),False{},ok) : {Bool.and(_,low) == False{} : Bool}
  {==}

# The exponent bits e are not all ones before the carry. Afterwards they
# can be, but then every fraction bit below them is clear.
def clean(+up: Bool,f: List<&2,Bool>,+e: List<&2,Bool>,ok: {B.uniform(True{},e) == False{} : Bool}) ->
  {S.nan_bits(B.width(f),B.width(e),S.carry(up,S.glue(f,e))) == False{} : Bool}:
  match up f:
    case +u Nil{}: and_false(B.uniform(True{},B.truncate(B.width(e),S.carry(u,e))))
    case False{} +b <> +xs: fixed(xs,e,S.any_bit(b <> B.truncate(B.width(xs),S.glue(xs,e))),ok)
    case True{} False{} <> +xs: fixed(xs,e,True{},ok)
    case True{} True{} <> +xs: clean(True{},xs,e,ok)

def zeros_split(n: Nat,m: Nat) ->
  {B.zeros(Nat.add(n,m),Nil{}) == S.glue(B.zeros(n,Nil{}),B.truncate(m,Nil{})) : List<&2,Bool>}:
  match n m:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+ +k +j:
      %zeros_split(k,j) : {False{} <> B.zeros(Nat.add(k,j),Nil{}) == False{} <> _ : List<&2,Bool>}
      {==}

def split(n: Nat,+m: Nat,bits: List<&2,Bool>) ->
  {B.truncate(Nat.add(n,m),bits) == S.glue(B.truncate(n,bits),B.truncate(m,B.skip(n,bits))) : List<&2,Bool>}:
  match n bits:
    case 0n _: {==}
    case 1n+ +k Nil{}: zeros_split(1n+k,m)
    case 1n+ +k +b <> +xs:
      %split(k,m,xs) : {b <> B.truncate(Nat.add(k,m),xs) == b <> _ : List<&2,Bool>}
      {==}

def carried(+up: Bool,+bits: List<&2,Bool>,
  ok: {B.uniform(True{},B.truncate(8n,B.skip(23n,bits))) == False{} : Bool}) ->
  {S.nan_bits(23n,8n,S.carry(up,B.truncate(31n,bits))) == False{} : Bool}:
  +f = B.truncate(23n,bits)
  +e = B.truncate(8n,B.skip(23n,bits))
  %Equal.sym(List<&2,Bool>,B.truncate(31n,bits),S.glue(f,e),split(23n,8n,bits)) :
    {S.nan_bits(23n,8n,S.carry(up,_)) == False{} : Bool}
  %truncate_width(23n,bits) : {S.nan_bits(_,8n,S.carry(up,S.glue(f,e))) == False{} : Bool}
  %truncate_width(8n,B.skip(23n,bits)) :
    {S.nan_bits(B.width(f),_,S.carry(up,S.glue(f,e))) == False{} : Bool}
  clean(up,f,e,ok)

def rounded(+n: Nat,+bits: List<&2,Bool>,
  ok: {B.uniform(True{},B.truncate(8n,B.skip(23n,B.skip(1n+n,bits)))) == False{} : Bool}) ->
  {S.nan_bits(23n,8n,S.round_bits(n,bits)) == False{} : Bool}:
  +rest = B.truncate(31n,B.skip(1n+n,bits))
  carried(Bool.and(B.at(n,bits),Bool.or(S.any_bit(B.truncate(n,bits)),B.at(0n,rest))),B.skip(1n+n,bits),ok)

def round_width(+n: Nat,+bits: List<&2,Bool>) -> {B.width(S.round_bits(n,bits)) == 31n : Nat}:
  +rest = B.truncate(31n,B.skip(1n+n,bits))
  +up = Bool.and(B.at(n,bits),Bool.or(S.any_bit(B.truncate(n,bits)),B.at(0n,rest)))
  %Equal.sym(Nat,B.width(S.carry(up,rest)),B.width(rest),carry_width(up,rest)) : {_ == 31n : Nat}
  truncate_width(31n,B.skip(1n+n,bits))

def both(a: Nat,b: Nat) -> {Nat.is_eq(a,b) == Nat.is_eq(Z.twice(a),Z.twice(b)) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+x 1n+y: both(x,y)

def parity(a: Nat,b: Nat) -> {False{} == Nat.is_eq(Z.twice(a),1n+Z.twice(b)) : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n+x 1n+y: parity(x,y)

def differ(x: Nat,b: Nat,small: Z.Below(x,b)) -> {Nat.is_eq(x,b) == False{} : Bool}:
  match x b:
    case _ 0n:
      match small:
    case 0n 1n+_: {==}
    case 1n+i 1n+j: differ(i,j,small)

def room(x: Nat,b: Nat,small: Z.Below(x,b)) -> Z.Below(x,1n+b):
  match x b:
    case _ 0n:
      match small:
    case 0n 1n+_: Unit{}
    case 1n+i 1n+j: room(i,j,small)

# A list of ones is the largest value of its width.
def full(bits: List<&2,Bool>) ->
  {B.uniform(True{},bits) == Nat.is_eq(B.value(bits),Z.mask(B.width(bits))) : Bool}:
  match bits:
    case Nil{}: {==}
    case True{} <> +xs:
      %Equal.sym(Bool,B.uniform(True{},xs),Nat.is_eq(B.value(xs),Z.mask(B.width(xs))),full(xs)) :
        {_ == Nat.is_eq(Z.twice(B.value(xs)),Z.twice(Z.mask(B.width(xs)))) : Bool}
      both(B.value(xs),Z.mask(B.width(xs)))
    case False{} <> +xs: parity(B.value(xs),Z.mask(B.width(xs)))

# A normal exponent stays below 255 after the change of offset.
def partial(+m: Nat,fits: Z.Below(m,255n),small: Z.Below(m,255n)) -> {B.uniform(True{},B.digits(8n,m)) == False{} : Bool}:
  %Equal.sym(Bool,B.uniform(True{},B.digits(8n,m)),
    Nat.is_eq(B.value(B.digits(8n,m)),Z.mask(B.width(B.digits(8n,m)))),full(B.digits(8n,m))) :
    {_ == False{} : Bool}
  %Equal.sym(Nat,B.value(B.digits(8n,m)),m,B.recover(8n,m,room(m,255n,fits))) :
    {Nat.is_eq(_,255n) == False{} : Bool}
  differ(m,255n,small)

def Off(b: Bool) -> Type:
  match b:
    case False{}: Unit
    case True{}: Empty

def no(e: {False{} == True{} : Bool}) -> Empty:
  %e : Off(_)
  Unit{}

def less(x: Nat,b: Nat,lt: {Nat.is_lt(x,b) == True{} : Bool}) -> Z.Below(x,b):
  match x b:
    case 0n 0n: Empty.absurd(Empty,no(lt))
    case 1n+_ 0n: Empty.absurd(Empty,no(lt))
    case 0n 1n+_: Unit{}
    case 1n+i 1n+j: less(i,j,lt)

def reduced(a: Nat,x: Nat,c: Nat,lt: {Nat.is_lt(x,Nat.add(a,1n+c)) == True{} : Bool}) ->
  Z.Below(Nat.sub(x,a),1n+c):
  match a x:
    case 0n 0n: Unit{}
    case 1n+_ 0n: Unit{}
    case 0n 1n+i: less(1n+i,1n+c,lt)
    case 1n+k 1n+i: reduced(k,i,c,lt)

# A subnormal result leaves its whole exponent field clear before the carry.
def skip_nil(n: Nat) -> {B.skip(n,Nil{}) == Nil{} : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def merge(k: Nat,+n: Nat,bits: List<&2,Bool>) ->
  {B.skip(n,B.skip(k,bits)) == B.skip(Nat.add(k,n),bits) : List<&2,Bool>}:
  match k bits:
    case 0n _: {==}
    case 1n+_ Nil{}: skip_nil(n)
    case 1n+i b <> xs: merge(i,n,xs)

def past(bits: List<&2,Bool>) -> {B.skip(B.width(bits),bits) == Nil{} : List<&2,Bool>}:
  match bits:
    case Nil{}: {==}
    case b <> xs: past(xs)

def gone(+j: Nat,+bits: List<&2,Bool>,wide: {B.width(bits) == 53n : Nat}) ->
  {B.skip(23n,B.skip(Nat.add(30n,j),bits)) == Nil{} : List<&2,Bool>}:
  +ys = B.skip(30n,bits)
  %merge(30n,j,bits) : {B.skip(23n,_) == Nil{} : List<&2,Bool>}
  %Equal.sym(List<&2,Bool>,B.skip(23n,B.skip(j,ys)),B.skip(Nat.add(j,23n),ys),merge(j,23n,ys)) :
    {_ == Nil{} : List<&2,Bool>}
  %Equal.sym(Nat,Nat.add(j,23n),Nat.add(23n,j),N.swap(j,23n)) : {B.skip(_,ys) == Nil{} : List<&2,Bool>}
  %merge(23n,j,ys) : {_ == Nil{} : List<&2,Bool>}
  %Equal.sym(List<&2,Bool>,B.skip(23n,ys),B.skip(53n,bits),merge(30n,23n,bits)) :
    {B.skip(j,_) == Nil{} : List<&2,Bool>}
  %wide : {B.skip(j,B.skip(_,bits)) == Nil{} : List<&2,Bool>}
  %Equal.sym(List<&2,Bool>,B.skip(B.width(bits),bits),Nil{},past(bits)) :
    {B.skip(j,_) == Nil{} : List<&2,Bool>}
  skip_nil(j)

def positive(b: Nat,x: Nat,lt: {Nat.is_lt(x,b) == True{} : Bool}) ->
  {Nat.sub(b,x) == 1n+pred(Nat.sub(b,x)) : Nat}:
  match b x:
    case 0n 0n: Empty.absurd({0n == 1n : Nat},no(lt))
    case 0n 1n+_: Empty.absurd({0n == 1n : Nat},no(lt))
    case 1n+_ 0n: {==}
    case 1n+k 1n+i: positive(k,i,lt)

def longer(+frac: List<&2,Bool>,wide: {B.width(frac) == 52n : Nat}) ->
  {B.width(S.glue(frac,True{} <> Nil{})) == 53n : Nat}:
  %Equal.sym(Nat,B.width(S.glue(frac,True{} <> Nil{})),Nat.add(B.width(frac),1n),glue_width(frac,True{} <> Nil{})) :
    {_ == 53n : Nat}
  %Equal.sym(Nat,B.width(frac),52n,wide) : {Nat.add(_,1n) == 53n : Nat}
  {==}

def clear(+j: Nat,+bits: List<&2,Bool>,wide: {B.width(bits) == 53n : Nat}) ->
  {B.uniform(True{},B.truncate(8n,B.skip(23n,B.skip(1n+Nat.add(28n,1n+j),bits)))) == False{} : Bool}:
  %N.right_succ(28n,j) : {B.uniform(True{},B.truncate(8n,B.skip(23n,B.skip(1n+_,bits)))) == False{} : Bool}
  %Equal.sym(List<&2,Bool>,B.skip(23n,B.skip(Nat.add(30n,j),bits)),Nil{},gone(j,bits,wide)) :
    {B.uniform(True{},B.truncate(8n,_)) == False{} : Bool}
  {==}

def tiny(+exp: Nat,+frac: List<&2,Bool>,lt: {Nat.is_lt(exp,897n) == True{} : Bool},
  wide: {B.width(frac) == 52n : Nat}) ->
  {S.nan_bits(23n,8n,S.round_bits(Nat.add(28n,Nat.sub(897n,exp)),S.glue(frac,True{} <> Nil{}))) == False{} : Bool}:
  +bits = S.glue(frac,True{} <> Nil{})
  +j = pred(Nat.sub(897n,exp))
  %Equal.sym(Nat,Nat.sub(897n,exp),1n+j,positive(897n,exp,lt)) :
    {S.nan_bits(23n,8n,S.round_bits(Nat.add(28n,_),bits)) == False{} : Bool}
  rounded(Nat.add(28n,1n+j),bits,clear(j,bits,longer(frac,wide)))

# The kept fraction of a normal value ends at the new exponent field.
def field(+frac: List<&2,Bool>,+e: List<&2,Bool>,wide: {B.width(frac) == 52n : Nat},
  size: {B.width(e) == 8n : Nat}) ->
  {B.truncate(8n,B.skip(23n,B.skip(29n,S.glue(frac,e)))) == e : List<&2,Bool>}:
  %Equal.sym(List<&2,Bool>,B.skip(23n,B.skip(29n,S.glue(frac,e))),B.skip(52n,S.glue(frac,e)),
    merge(29n,23n,S.glue(frac,e))) : {B.truncate(8n,_) == e : List<&2,Bool>}
  %wide : {B.truncate(8n,B.skip(_,S.glue(frac,e))) == e : List<&2,Bool>}
  %Equal.sym(List<&2,Bool>,B.skip(B.width(frac),S.glue(frac,e)),e,above(frac,e)) :
    {B.truncate(8n,_) == e : List<&2,Bool>}
  %size : {B.truncate(_,e) == e : List<&2,Bool>}
  whole(e)

def inner(+frac: List<&2,Bool>,+e: List<&2,Bool>,wide: {B.width(frac) == 52n : Nat},
  size: {B.width(e) == 8n : Nat},ok: {B.uniform(True{},e) == False{} : Bool}) ->
  {B.uniform(True{},B.truncate(8n,B.skip(23n,B.skip(29n,S.glue(frac,e))))) == False{} : Bool}:
  %Equal.sym(List<&2,Bool>,B.truncate(8n,B.skip(23n,B.skip(29n,S.glue(frac,e)))),e,field(frac,e,wide,size)) :
    {B.uniform(True{},_) == False{} : Bool}
  ok

def middle(+exp: Nat,+frac: List<&2,Bool>,+lt: {Nat.is_lt(exp,1151n) == True{} : Bool},
  wide: {B.width(frac) == 52n : Nat}) ->
  {S.nan_bits(23n,8n,S.round_bits(28n,S.glue(frac,B.digits(8n,Nat.sub(exp,896n))))) == False{} : Bool}:
  +m = Nat.sub(exp,896n)
  +e = B.digits(8n,m)
  rounded(28n,S.glue(frac,e),inner(frac,e,wide,B.size(8n,m),
    partial(m,reduced(896n,exp,254n,lt),reduced(896n,exp,254n,lt))))

def Narrow(+bits: List<&2,Bool>) -> Type:
  {B.width(bits) == 31n : Nat} & {S.nan_bits(23n,8n,bits) == False{} : Bool}

def select(+c: Bool,+a: List<&2,Bool>,+b: List<&2,Bool>,
  yes: {c == True{} : Bool} -> Narrow(a),other: Narrow(b)) -> Narrow(Bool.pick(List<&2,Bool>,c,a,b)):
  match c:
    case True{}: yes({==})
    case False{}: other

def narrow(+exp: Nat,+frac: List<&2,Bool>,+wide: {B.width(frac) == 52n : Nat}) -> Narrow(S.demoted(exp,frac)):
  +low = S.round_bits(Nat.add(28n,Nat.sub(897n,exp)),S.glue(frac,True{} <> Nil{}))
  +mid = S.round_bits(28n,S.glue(frac,B.digits(8n,Nat.sub(exp,896n))))
  +top = B.zeros(23n,B.ones(8n))
  select(Nat.is_lt(exp,897n),low,Bool.pick(List<&2,Bool>,Nat.is_lt(exp,1151n),mid,top),
    lt => (round_width(Nat.add(28n,Nat.sub(897n,exp)),S.glue(frac,True{} <> Nil{})),tiny(exp,frac,lt,wide)),
    select(Nat.is_lt(exp,1151n),mid,top,
      lt => (round_width(28n,S.glue(frac,B.digits(8n,Nat.sub(exp,896n)))),middle(exp,frac,lt,wide)),
      ({==},{==})))

# The sign above the magnitude does not take part in the NaN test.
def cut(n: Nat,m: Nat,bits: List<&2,Bool>,+high: List<&2,Bool>,wide: {B.width(bits) == Nat.add(n,m) : Nat}) ->
  {B.truncate(n,S.glue(bits,high)) == B.truncate(n,bits) : List<&2,Bool>}:
  match n bits:
    case 0n _: {==}
    case 1n+ +k Nil{}:
      Empty.absurd({B.truncate(1n+k,high) == B.truncate(1n+k,Nil{}) : List<&2,Bool>},
        nonzero(Nat.add(k,m),wide))
    case 1n+ +k +b <> +xs:
      %Equal.sym(List<&2,Bool>,B.truncate(k,S.glue(xs,high)),B.truncate(k,xs),
        cut(k,m,xs,high,down(B.width(xs),Nat.add(k,m),wide))) :
        {b <> _ == b <> B.truncate(k,xs) : List<&2,Bool>}
      {==}

def rest(n: Nat,m: Nat,bits: List<&2,Bool>,+high: List<&2,Bool>,wide: {B.width(bits) == Nat.add(n,m) : Nat}) ->
  {B.skip(n,S.glue(bits,high)) == S.glue(B.skip(n,bits),high) : List<&2,Bool>}:
  match n bits:
    case 0n _: {==}
    case 1n+ +k Nil{}:
      Empty.absurd({B.skip(1n+k,high) == high : List<&2,Bool>},nonzero(Nat.add(k,m),wide))
    case 1n+ +k b <> +xs: rest(k,m,xs,high,down(B.width(xs),Nat.add(k,m),wide))

def left(n: Nat,m: Nat,bits: List<&2,Bool>,wide: {B.width(bits) == Nat.add(n,m) : Nat}) ->
  {B.width(B.skip(n,bits)) == m : Nat}:
  match n bits:
    case 0n _: wide
    case 1n+ +k Nil{}: Empty.absurd({0n == m : Nat},nonzero(Nat.add(k,m),wide))
    case 1n+ +k b <> +xs: left(k,m,xs,down(B.width(xs),Nat.add(k,m),wide))

def signed(+bits: List<&2,Bool>,+high: List<&2,Bool>,+wide: {B.width(bits) == 31n : Nat}) ->
  {S.nan_bits(23n,8n,S.glue(bits,high)) == S.nan_bits(23n,8n,bits) : Bool}:
  +e = B.skip(23n,bits)
  +want = S.nan_bits(23n,8n,bits)
  %Equal.sym(List<&2,Bool>,B.truncate(23n,S.glue(bits,high)),B.truncate(23n,bits),cut(23n,8n,bits,high,wide)) :
    {Bool.and(B.uniform(True{},B.truncate(8n,B.skip(23n,S.glue(bits,high)))),S.any_bit(_)) == want : Bool}
  %Equal.sym(List<&2,Bool>,B.skip(23n,S.glue(bits,high)),S.glue(e,high),rest(23n,8n,bits,high,wide)) :
    {Bool.and(B.uniform(True{},B.truncate(8n,_)),S.any_bit(B.truncate(23n,bits))) == want : Bool}
  %Equal.sym(List<&2,Bool>,B.truncate(8n,S.glue(e,high)),B.truncate(8n,e),
    cut(8n,0n,e,high,left(23n,8n,bits,wide))) :
    {Bool.and(B.uniform(True{},_),S.any_bit(B.truncate(23n,bits))) == want : Bool}
  {==}

def full_width(+bits: List<&2,Bool>,+sign: Bool,wide: {B.width(bits) == 31n : Nat}) ->
  {B.width(S.glue(bits,sign <> Nil{})) == 32n : Nat}:
  %Equal.sym(Nat,B.width(S.glue(bits,sign <> Nil{})),Nat.add(B.width(bits),1n),glue_width(bits,sign <> Nil{})) :
    {_ == 32n : Nat}
  %Equal.sym(Nat,B.width(bits),31n,wide) : {Nat.add(_,1n) == 32n : Nat}
  {==}

def finish(+bits: List<&2,Bool>,+sign: Bool,ok: Narrow(bits)) ->
  {S.ordered32(B.value(S.glue(bits,sign <> Nil{}))) == True{} : Bool}:
  (+wide,clean) = ok
  +all = S.glue(bits,sign <> Nil{})
  %full_width(bits,sign,wide) : {Bool.not(S.nan_bits(23n,8n,B.digits(_,B.value(all)))) == True{} : Bool}
  %Equal.sym(List<&2,Bool>,B.digits(B.width(all),B.value(all)),all,reread(all)) :
    {Bool.not(S.nan_bits(23n,8n,_)) == True{} : Bool}
  %Equal.sym(Bool,S.nan_bits(23n,8n,all),S.nan_bits(23n,8n,bits),signed(bits,sign <> Nil{},wide)) :
    {Bool.not(_) == True{} : Bool}
  %Equal.sym(Bool,S.nan_bits(23n,8n,bits),False{},clean) : {Bool.not(_) == True{} : Bool}
  {==}

def ordered(+x: Nat) -> {S.ordered32(S.demoted64(x)) == True{} : Bool}:
  +bits = B.digits(64n,x)
  +frac = B.truncate(52n,bits)
  +exp = B.value(B.truncate(11n,B.skip(52n,bits)))
  finish(S.demoted(exp,frac),B.at(63n,bits),narrow(exp,frac,truncate_width(52n,bits)))
