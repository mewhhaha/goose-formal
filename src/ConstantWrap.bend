import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Compiler.bend as C
import ./Mask.bend as M
import ./MemoField.bend as F
import ./Positive.bend as P
import ./ProbeTable.bend as T
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TwoBits.bend as D

# The type widths used by the checker are all strictly below 63 when
# a mask is needed. The intermediate power is positive as an i64.
def power(+n: Nat) -> Nat:
  B.low(64n,B.shift(B.low(6n,n),1n))

def packed(+n: Nat, small: Z.Below(n,63n), count: Z.Below(n,64n)) ->
  {power(n) == Z.weight(n) : Nat}:
  %Equal.sym(Nat,B.low(6n,n),n,B.recover(6n,n,count)) :
    {B.low(64n,B.shift(_,1n)) == Z.weight(n) : Nat}
  %Equal.sym(Nat,B.shift(n,1n),Z.weight(n),B.unit_weight(n)) :
    {B.low(64n,_) == Z.weight(n) : Nat}
  B.recover(64n,Z.weight(n),T.small(n,64n,A.weaken(n,63n,small)))

def sub_zero(+width: Nat, +x: Nat) -> {S.difference(width,x,0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+y: {==}

def positive(+width: Nat, +x: Nat, ok: {Z.high(width,1n+x) == False{} : Bool},
             bit: {Z.high(width,1n) == False{} : Bool}) ->
  {S.safe(S.Minus{},width,1n+x,1n) == True{} : Bool}:
  +other = S.test(S.Minus{},width,S.rank(width,1n+x),S.rank(width,1n))
  %Equal.sym(Bool,Z.high(width,1n+x),False{},ok) :
    {Bool.or(Bool.not(Bool.or(_,Z.high(width,1n))),other) == True{} : Bool}
  %Equal.sym(Bool,Z.high(width,1n),False{},bit) :
    {Bool.or(Bool.not(Bool.or(False{},_)),other) == True{} : Bool}
  {==}

def minus(x: S.Value, policy: S.Policy) -> S.Value:
  S.calculate(S.Minus{},False{},policy,x,S.word(1n))

def subtraction(+width: Nat, +x: Nat, ok: {Z.high(width,1n+x) == False{} : Bool},
                bit: {Z.high(width,1n) == False{} : Bool}) ->
  {S.calculate_at(width,S.Minus{},False{},S.Exact{},S.word(1n+x),S.word(1n)) == S.word(x) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Minus{},width,1n+x,1n),True{},positive(width,x,ok,bit)) :
    {S.checked(_,S.difference(1n+width,x,0n)) == S.word(x) : S.Value}
  %sub_zero(1n+width,x) : {S.word(S.difference(1n+width,x,0n)) == S.word(_) : S.Value}
  {==}

def reduction(+v: S.Value) ->
  {minus(v,S.Exact{}) == S.calculate_at(63n,S.Minus{},False{},S.Exact{},v,S.word(1n)) : S.Value}:
  {==}

def down(+x: Nat, ok: {Z.high(63n,1n+x) == False{} : Bool}) ->
  {minus(S.word(1n+x),S.Exact{}) == S.word(x) : S.Value}:
  +v = S.word(1n+x)
  %Equal.sym(S.Value,minus(v,S.Exact{}),S.calculate_at(63n,S.Minus{},False{},S.Exact{},v,S.word(1n)),
    reduction(v)) : {_ == S.word(x) : S.Value}
  subtraction(63n,x,ok,{==})

def one(x: S.Value, policy: S.Policy) -> S.Value:
  S.binary(S.ShiftLeft{64n},S.Exact{},S.word(1n),S.apply(~S.narrow,S.word(6n),S.checked_signed(policy,6n,x)))

def shift(+n: Nat, small: Z.Below(n,63n), fit: Z.Below(n,64n), count: Z.Below(n,64n)) ->
  {one(S.word(n),S.Exact{}) == S.word(Z.weight(n)) : S.Value}:
  %Equal.sym(Bool,Z.high(6n,n),False{},T.sign(6n,n,fit)) :
    {S.binary(S.ShiftLeft{64n},S.Exact{},S.word(1n),
      S.apply(~S.narrow,S.word(6n),S.within(Bool.not(_),S.word(n)))) == S.word(Z.weight(n)) : S.Value}
  %packed(n,small,count) : {S.word(power(n)) == S.word(_) : S.Value}
  {==}

def successor(+n: Nat) -> {Z.weight(n) == 1n+Z.mask(n) : Nat}:
  {==}

def mask(+n: Nat, small: Z.Below(n,63n), fit: Z.Below(n,64n), count: Z.Below(n,64n), bound: Z.Below(n,63n)) ->
  {minus(one(S.word(n),S.Exact{}),S.Exact{}) == S.word(Z.mask(n)) : S.Value}:
  %Equal.sym(S.Value,one(S.word(n),S.Exact{}),S.word(Z.weight(n)),shift(n,small,fit,count)) :
    {minus(_,S.Exact{}) == S.word(Z.mask(n)) : S.Value}
  %Equal.sym(Nat,Z.weight(n),1n+Z.mask(n),successor(n)) :
    {minus(S.word(_),S.Exact{}) == S.word(Z.mask(n)) : S.Value}
  down(Z.mask(n),T.sign(63n,Z.weight(n),T.small(n,63n,bound)))

def sign(+k: Nat, small: Z.Below(k,63n), fit: Z.Below(k,64n), count: Z.Below(k,64n),
         nonnegative: {Z.high(63n,1n+k) == False{} : Bool}) ->
  {one(minus(S.word(1n+k),S.Exact{}),S.Exact{}) == S.word(Z.weight(k)) : S.Value}:
  %Equal.sym(S.Value,minus(S.word(1n+k),S.Exact{}),S.word(k),down(k,nonnegative)) :
    {one(_,S.Exact{}) == S.word(Z.weight(k)) : S.Value}
  shift(k,small,fit,count)

# The compiler complements a low-bit mask and ORs the resulting high
# ones into a negative constant. Read the result as a low-bit prefix
# followed by a run of ones, independently of the numeric operations.
def flipped(+n: Nat, +extra: Nat) -> List<&2,Bool>:
  +width = Nat.add(n,extra)
  B.truncate(width,B.xor(B.digits(width,Z.mask(n)),D.ones(width)))

def zeros(+m: Nat) -> {flipped(0n,m) == D.ones(m) : List<&2,Bool>}:
  match m:
    case 0n: {==}
    case 1n++k:
      %zeros(k) : {flipped(0n,1n+k) == True{} <> _ : List<&2,Bool>}
      {==}

def invert(+n: Nat, +extra: Nat) ->
  {flipped(n,extra) == B.zeros(n,D.ones(extra)) : List<&2,Bool>}:
  match n:
    case 0n: zeros(extra)
    case 1n++k:
      +v = Z.mask(k)
      +w = Nat.add(k,extra)
      +lhs = flipped(1n+k,extra)
      %invert(k,extra) : {lhs == False{} <> _ : List<&2,Bool>}
      %M.one(v) : {lhs == Bool.xor(_,True{}) <> flipped(k,extra) : List<&2,Bool>}
      %M.next(v) : {lhs == Bool.xor(B.odd(1n+Z.twice(v)),True{}) <>
        B.truncate(w,B.xor(B.digits(w,_),D.ones(w))) : List<&2,Bool>}
      {==}

def true_or(+a: Bool) -> {Bool.or(a,True{}) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def keep(+a: Bool) -> {Bool.or(a,False{}) == a : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def ones(+n: Nat, +x: Nat) ->
  {B.union(B.digits(n,x),D.ones(n)) == D.ones(n) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++k:
      +lhs = B.union(B.digits(1n+k,x),D.ones(1n+k))
      %true_or(B.odd(x)) : {lhs == _ <> D.ones(k) : List<&2,Bool>}
      %ones(k,B.half(x)) : {lhs == Bool.or(B.odd(x),True{}) <> _ : List<&2,Bool>}
      {==}

def prefix(+n: Nat, +extra: Nat, +x: Nat) ->
  {B.union(B.digits(Nat.add(n,extra),x),B.zeros(n,D.ones(extra))) == B.prefix_bits(n,x,D.ones(extra)) : List<&2,Bool>}:
  match n:
    case 0n: ones(extra,x)
    case 1n++k:
      +lhs = B.union(B.digits(Nat.add(1n+k,extra),x),B.zeros(1n+k,D.ones(extra)))
      %keep(B.odd(x)) : {lhs == _ <> B.prefix_bits(k,B.half(x),D.ones(extra)) : List<&2,Bool>}
      %prefix(k,extra,B.half(x)) : {lhs == Bool.or(B.odd(x),False{}) <> _ : List<&2,Bool>}
      {==}

def high(+n: Nat, extra: Nat, x: Nat) -> Nat:
  B.value(B.prefix_bits(n,x,D.ones(extra)))

def fill(+n: Nat, +extra: Nat, +x: Nat) ->
  {B.word_or(Nat.add(n,extra),x,B.exclusive(Nat.add(n,extra),Z.mask(n),Z.mask(Nat.add(n,extra)))) ==
   high(n,extra,x) : Nat}:
  +w = Nat.add(n,extra)
  +a = Z.mask(n)
  +b = B.exclusive(w,a,Z.mask(w))
  %prefix(n,extra,x) : {B.word_or(w,x,b) == B.value(_) : Nat}
  %invert(n,extra) : {B.word_or(w,x,b) == B.value(B.union(B.digits(w,x),_)) : Nat}
  %F.invert(w,a) : {B.word_or(w,x,b) == B.value(B.union(B.digits(w,x),_)) : Nat}
  B.word_or_bits(w,x,b)

def extend(+n: Nat, +extra: Nat, +x: Nat, width: {64n == Nat.add(n,extra) : Nat}) ->
  {B.word_or(64n,x,B.xor_negative(Z.mask(n),0n)) == high(n,extra,x) : Nat}:
  +a = Z.mask(n)
  %Equal.sym(Nat,B.xor_negative(a,0n),B.exclusive(64n,a,Z.mask(64n)),F.complement(a)) :
    {B.word_or(64n,x,_) == high(n,extra,x) : Nat}
  %Equal.sym(Nat,64n,Nat.add(n,extra),width) :
    {B.word_or(_,x,B.exclusive(_,a,Z.mask(_))) == high(n,extra,x) : Nat}
  fill(n,extra,x)

def answer(unsigned: Bool, negative: Bool, +lo: Nat, hi: Nat) -> Nat:
  Bool.pick(Nat,unsigned,lo,Bool.pick(Nat,negative,hi,lo))

def signed(+n: Nat, +k: Nat, extra: Nat, x: Nat, unsigned: Bool) -> Nat:
  +lo = B.low(n,x)
  answer(unsigned,B.test(k,lo),lo,high(n,extra,lo))

def check(unsigned: Bool, negative: Bool, +lo: Nat, hi: Nat) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},S.invert(S.bit(unsigned)),S.bit(negative)),S.word(hi),S.word(lo))

def select(+u: Bool, +b: Bool, +lo: Nat, +hi: Nat) ->
  {check(u,b,lo,hi) == S.word(answer(u,b,lo,hi)) : S.Value}:
  match u b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def sign_bit(+k: Nat, +extra: Nat, +x: Nat, width: {64n == Nat.add(1n+k,extra) : Nat}) ->
  {Nat.is_ne(B.masked(64n,x,Z.weight(k)),0n) == B.test(k,x) : Bool}:
  %Equal.sym(Nat,64n,Nat.add(1n+k,extra),width) :
    {Nat.is_ne(B.masked(_,x,Z.weight(k)),0n) == B.test(k,x) : Bool}
  %A.right_succ(k,extra) : {Nat.is_ne(B.masked(_,x,Z.weight(k)),0n) == B.test(k,x) : Bool}
  B.masked_bit(k,extra,x)

def low(+n: Nat, +extra: Nat, +x: Nat, width: {64n == Nat.add(n,extra) : Nat}) ->
  {B.masked(64n,x,Z.mask(n)) == B.low(n,x) : Nat}:
  %Equal.sym(Nat,64n,Nat.add(n,extra),width) : {B.masked(_,x,Z.mask(n)) == B.low(n,x) : Nat}
  M.low_mask(n,extra,x)

def evaluate_at(+x: Nat, u: S.Value, mask: S.Value, sign: S.Value) -> S.Value:
  S.bind(mask,+m =>
    S.bind(S.binary(S.BitAnd{64n},S.Exact{},S.word(x),m),+lo =>
      S.choose(S.binary(S.And{},S.Exact{},S.invert(u),
          S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},lo,sign),S.word(0n))),
        S.binary(S.BitOr{64n},S.Exact{},lo,S.binary(S.BitXor{64n},S.Exact{},m,S.boundary(True{},0n))),lo)))

def evaluate(x: Nat, u: Bool, mask: S.Value, sign: S.Value) -> S.Value:
  evaluate_at(x,S.bit(u),mask,sign)

def operation(+lo: Nat, u: Bool, mask: Nat, sign: Nat) -> S.Value:
  check(u,Nat.is_ne(B.masked(64n,lo,sign),0n),lo,B.word_or(64n,lo,B.xor_negative(mask,0n)))

def unroll(+x: Nat, +u: Bool, +mask: Nat, +sign: Nat) ->
  {evaluate(x,u,S.word(mask),S.word(sign)) == operation(B.masked(64n,x,mask),u,mask,sign) : S.Value}:
  {==}

def compute(+u: Bool, +x: Nat, +mask: Nat, +sign: Nat, +lo: Nat, +b: Bool, +hi: Nat,
            keep: {B.masked(64n,x,mask) == lo : Nat},
            top: {Nat.is_ne(B.masked(64n,lo,sign),0n) == b : Bool},
            fill: {B.word_or(64n,lo,B.xor_negative(mask,0n)) == hi : Nat}) ->
  {evaluate(x,u,S.word(mask),S.word(sign)) == S.word(answer(u,b,lo,hi)) : S.Value}:
  +goal = S.word(answer(u,b,lo,hi))
  +upper = B.word_or(64n,lo,B.xor_negative(mask,0n))
  %Equal.sym(S.Value,evaluate(x,u,S.word(mask),S.word(sign)),operation(B.masked(64n,x,mask),u,mask,sign),
    unroll(x,u,mask,sign)) : {_ == goal : S.Value}
  %Equal.sym(Nat,B.masked(64n,x,mask),lo,keep) : {operation(_,u,mask,sign) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_ne(B.masked(64n,lo,sign),0n),b,top) : {check(u,_,lo,upper) == goal : S.Value}
  %Equal.sym(Nat,upper,hi,fill) : {check(u,b,lo,_) == goal : S.Value}
  select(u,b,lo,hi)

def checked(+n: Nat, +k: Nat, +extra: Nat, +x: Nat, +u: Bool,
            +width: {64n == Nat.add(n,extra) : Nat}, +top: {64n == Nat.add(1n+k,extra) : Nat}) ->
  {evaluate(x,u,S.word(Z.mask(n)),S.word(Z.weight(k))) == S.word(signed(n,k,extra,x,u)) : S.Value}:
  +lo = B.low(n,x)
  compute(u,x,Z.mask(n),Z.weight(k),lo,B.test(k,lo),high(n,extra,lo),
    low(n,extra,x,width),sign_bit(k,extra,lo,top),extend(n,extra,lo,width))

def formula(+n: Nat, x: Nat, u: Bool, +policy: S.Policy) -> S.Value:
  evaluate(x,u,minus(one(S.word(n),policy),policy),one(minus(S.word(n),policy),policy))

def small(+n: Nat, ok: {Nat.is_lt(n,63n) == True{} : Bool}) -> Z.Below(n,63n):
  R.below(n,63n,%Equal.sym(Bool,Nat.is_lt(n,63n),True{},ok) : A.Truth(_) Unit{})

def fit(+n: Nat, ok: {Nat.is_lt(n,63n) == True{} : Bool}) -> Z.Below(n,64n):
  A.weaken(n,63n,small(n,ok))

def offset(+n: Nat, +k: Nat, step: {n == 1n+k : Nat}, +ok: {Nat.is_lt(k,63n) == True{} : Bool},
           bit: {Z.high(63n,1n+k) == False{} : Bool}) ->
  {one(minus(S.word(n),S.Exact{}),S.Exact{}) == S.word(Z.weight(k)) : S.Value}:
  %Equal.sym(Nat,n,1n+k,step) :
    {one(minus(S.word(_),S.Exact{}),S.Exact{}) == S.word(Z.weight(k)) : S.Value}
  sign(k,small(k,ok),fit(k,ok),fit(k,ok),bit)

def has_top(+n: Nat, +k: Nat, +extra: Nat, step: {n == 1n+k : Nat},
            width: {64n == Nat.add(n,extra) : Nat}) -> {64n == Nat.add(1n+k,extra) : Nat}:
  %step : {64n == Nat.add(_,extra) : Nat}
  width

def lower(+n: Nat, +k: Nat, step: {n == 1n+k : Nat}, ok: {Nat.is_lt(n,63n) == True{} : Bool}) ->
  {Nat.is_lt(k,63n) == True{} : Bool}:
  R.smaller(k,63n,A.weaken(k,62n,%step : Z.Below(_,63n) small(n,ok)))

def nonnegative(+n: Nat, +k: Nat, step: {n == 1n+k : Nat}, ok: {Nat.is_lt(n,63n) == True{} : Bool}) ->
  {Z.high(63n,1n+k) == False{} : Bool}:
  %step : {Z.high(63n,_) == False{} : Bool}
  T.sign(63n,n,%Equal.sym(Nat,63n,Nat.add(57n,6n),{==}) : Z.Below(n,Z.weight(_))
    P.widen(57n,6n,n,fit(n,ok)))

def arranged(+n: Nat, +k: Nat, +extra: Nat, +x: Nat, +u: Bool, +a: S.Value, +b: S.Value,
             width: {64n == Nat.add(n,extra) : Nat}, top: {64n == Nat.add(1n+k,extra) : Nat},
             first: {a == S.word(Z.mask(n)) : S.Value}, second: {b == S.word(Z.weight(k)) : S.Value}) ->
  {evaluate(x,u,a,b) == S.word(signed(n,k,extra,x,u)) : S.Value}:
  +goal = S.word(signed(n,k,extra,x,u))
  %Equal.sym(S.Value,a,S.word(Z.mask(n)),first) : {evaluate(x,u,_,b) == goal : S.Value}
  %Equal.sym(S.Value,b,S.word(Z.weight(k)),second) : {evaluate(x,u,S.word(Z.mask(n)),_) == goal : S.Value}
  checked(n,k,extra,x,u,width,top)

def exact(+n: Nat, +k: Nat, +extra: Nat, +x: Nat, +u: Bool, +step: {n == 1n+k : Nat},
          +width: {64n == Nat.add(n,extra) : Nat}, +ok: {Nat.is_lt(n,63n) == True{} : Bool}) ->
  {formula(n,x,u,S.Exact{}) == S.word(signed(n,k,extra,x,u)) : S.Value}:
  +a = minus(one(S.word(n),S.Exact{}),S.Exact{})
  +b = one(minus(S.word(n),S.Exact{}),S.Exact{})
  arranged(n,k,extra,x,u,a,b,width,has_top(n,k,extra,step,width),
    mask(n,small(n,ok),fit(n,ok),fit(n,ok),small(n,ok)),
    offset(n,k,step,lower(n,k,step,ok),nonnegative(n,k,step,ok)))

def convert(width: Nat, x: Nat, u: Bool) -> Nat:
  match width:
    case 8n: signed(8n,7n,56n,x,u)
    case 16n: signed(16n,15n,48n,x,u)
    case 32n: signed(32n,31n,32n,x,u)
    case _: x

def result(x: Nat, +id: Nat) -> Nat:
  convert(C.bits(C.primitive(id)),x,C.unsigned(C.primitive(id)))

def path(+x: Nat, +bits: S.Value, u: S.Value, +policy: S.Policy) -> S.Value:
  S.seq(bits,S.choose(S.binary(S.SignedGe{},S.Exact{},bits,S.word(64n)),S.word(x),
    evaluate_at(x,u,minus(one(bits,policy),policy),one(minus(bits,policy),policy))))

def route(+n: Nat, +x: Nat, +u: Bool, +policy: S.Policy, go: {Cmp.is_ge(Z.compare(n,64n)) == False{} : Bool}) ->
  {path(x,S.word(n),S.bit(u),policy) == formula(n,x,u,policy) : S.Value}:
  +out = formula(n,x,u,policy)
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(n,64n)),False{},go) :
    {S.choose(S.bit(_),S.word(x),out) == out : S.Value}
  {==}

def narrow(+n: Nat, +k: Nat, +extra: Nat, +x: Nat, +u: Bool, +step: {n == 1n+k : Nat},
          +width: {64n == Nat.add(n,extra) : Nat}, +ok: {Nat.is_lt(n,63n) == True{} : Bool},
          go: {Cmp.is_ge(Z.compare(n,64n)) == False{} : Bool}) ->
  {path(x,S.word(n),S.bit(u),S.Exact{}) == S.word(signed(n,k,extra,x,u)) : S.Value}:
  %exact(n,k,extra,x,u,step,width,ok) : {path(x,S.word(n),S.bit(u),S.Exact{}) == _ : S.Value}
  route(n,x,u,S.Exact{},go)
