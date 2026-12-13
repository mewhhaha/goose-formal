import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Groups.bend as F
import ./Leb.bend as D
import ./LebWrite.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as U
import ./SignedWrite.bend as J
import ./Sleb.bend as T

# Count groups beyond the current byte. Unsigned LEB128 reserves
# seven payload bits in the last byte, signed LEB128 reserves six.
def extra(n: Nat, x: Nat) -> Nat:
  match n x:
    case 0n _:
      0n
    case 1n+j 0n:
      0n
    case 1n+j 1n+y:
      1n+extra(j,B.high(7n,1n+y))

def final(+a: Nat, +q: Nat) ->
  {S.count(D.emit(a,q,Nil{})) == 1n : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+y:
      {==}

def prepend(+n: Nat, +a: Nat, +q: Nat, +tail: List<&2,Nat>,
            size: {S.count(tail) == 1n+extra(n,B.high(7n,q)) : Nat}) ->
  {S.count(D.emit(a,q,tail)) == 1n+extra(1n+n,q) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+y:
      %size : {1n+S.count(tail) == 1n+_ : Nat}
      {==}

def unsigned_size(n: Nat, +x: Nat) ->
  {S.count(D.encode(1n+n,x)) == 1n+extra(n,B.high(7n,x)) : Nat}:
  match n:
    case 0n:
      final(B.low(7n,x),B.high(7n,x))
    case 1n+j:
      +j = j
      +q = B.high(7n,x)
      prepend(j,B.low(7n,x),q,D.encode(1n+j,q),unsigned_size(j,q))

def signed_size(n: Nat, +s: Bool, +x: Nat) ->
  {S.count(T.encode(1n+n,s,x)) == 1n+extra(n,B.high(6n,x)) : Nat}:
  match n:
    case 0n:
      final(C.word(7n,s,x),B.high(6n,x))
    case 1n+j:
      +j = j
      +q = B.high(7n,x)
      prepend(j,C.word(7n,s,x),B.high(6n,x),T.encode(1n+j,s,q),signed_size(j,s,q))

# Three Goose loops have the same updates. The signed loop stops at
# a representable last signed group. A local index is nonnegative on
# the slow path and uses arithmetic shifts even there.
type Mode is Data:
  Unsigned{}
  Signed{negative: Bool}
  Local{}

def test(k: Mode, +v: S.Value) -> S.Value:
  match k:
    case Unsigned{}:
      S.binary(S.Ne{},S.Exact{},v,S.word(0n))
    case Signed{s}:
      S.binary(S.Or{},S.Exact{},
        S.binary(S.SignedLt{},S.Exact{},v,S.boundary(True{},6n)),
        S.binary(S.SignedGe{},S.Exact{},v,S.word(64n)))
    case Local{}:
      S.binary(S.SignedGt{},S.Exact{},v,S.word(0n))

def shift(k: Mode, v: S.Value) -> S.Value:
  match k:
    case Unsigned{}:
      S.apply(~S.shr,v,S.word(7n))
    case _:
      S.apply(~S.shr_signed,v,S.word(7n))

def loop(n: Nat, +k: Mode, +i: S.Value, +v: S.Value) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+j:
      both = S.apply(~S.pair,S.apply(~S.endpoint,S.word(1n),i),shift(k,v))
      S.resume(S.choose(test(k,v),both,i),+a => +b => loop(j,k,a,b))

def more(k: Mode, +v: Nat) -> Bool:
  match k:
    case Unsigned{}:
      Nat.is_ne(v,0n)
    case Signed{s}:
      Bool.or(Bool.not(S.lower_bound(6n,v)),Cmp.is_ge(Z.compare(v,64n)))
    case Local{}:
      Cmp.is_gt(Z.compare(v,0n))

def shifted(k: Mode, v: Nat) -> Nat:
  match k:
    case Unsigned{}:
      B.high(7n,v)
    case _:
      S.signed_shift(v,7n)

def either(+a: Bool, +b: Bool) ->
  {S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def flag(+k: Mode, +v: Nat) ->
  {test(k,S.word(v)) == S.bit(more(k,v)) : S.Value}:
  match k:
    case Unsigned{}:
      {==}
    case Signed{s}:
      either(Bool.not(S.lower_bound(6n,v)),Cmp.is_ge(Z.compare(v,64n)))
    case Local{}:
      {==}

def division(+k: Mode, +v: Nat) ->
  {shift(k,S.word(v)) == S.word(shifted(k,v)) : S.Value}:
  match k:
    case Unsigned{}:
      {==}
    case Signed{s}:
      {==}
    case Local{}:
      {==}

def run(n: Nat, k: Mode, i: Nat, v: Nat) -> S.Value:
  loop(n,k,S.word(i),S.word(v))

def select(+n: Nat, +k: Mode, +i: Nat, +q: Nat, +b: Bool) ->
  {S.resume(S.choose(S.bit(b),S.Good{S.Pair{S.Word{1n+i},S.Word{q}}},S.word(i)),
      +a => +v => loop(n,k,a,v)) ==
   S.choose(S.bit(b),run(n,k,1n+i,q),S.word(i)) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def step(+n: Nat, +k: Mode, +i: Nat, +v: Nat) ->
  {run(1n+n,k,i,v) == S.choose(S.bit(more(k,v)),run(n,k,1n+i,shifted(k,v)),S.word(i)) : S.Value}:
  +control = test(k,S.word(v))
  +next = shift(k,S.word(v))
  +choice = S.bit(more(k,v))
  +goal = S.choose(choice,run(n,k,1n+i,shifted(k,v)),S.word(i))
  %Equal.sym(S.Value,control,choice,flag(k,v)) :
    {S.resume(S.choose(_,S.apply(~S.pair,S.word(1n+i),next),S.word(i)),+a => +b => loop(n,k,a,b)) == goal : S.Value}
  %Equal.sym(S.Value,next,S.word(shifted(k,v)),division(k,v)) :
    {S.resume(S.choose(choice,S.apply(~S.pair,S.word(1n+i),_),S.word(i)),+a => +b => loop(n,k,a,b)) == goal : S.Value}
  select(n,k,i,shifted(k,v),more(k,v))

def word(k: Mode, x: Nat) -> Nat:
  match k:
    case Signed{s}:
      C.word(64n,s,x)
    case _:
      x

def remaining(k: Mode, x: Nat) -> Nat:
  match k:
    case Signed{s}:
      B.high(6n,x)
    case _:
      x

def positive(+x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {Z.high(63n,x) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,x),Nat.is_ne(B.high(63n,x),0n),F.large(63n,x)) :
    {_ == False{} : Bool}
  %Equal.sym(Nat,B.high(63n,x),0n,C.zero(63n,x,fit)) : {Nat.is_ne(_,0n) == False{} : Bool}
  {==}

def quotient(+k: Mode, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {shifted(k,word(k,x)) == word(k,B.high(7n,x)) : Nat}:
  match k:
    case Unsigned{}:
      {==}
    case Signed{s}:
      J.arithmetic(s,x,fit)
    case Local{}:
      %Equal.sym(Bool,Z.high(63n,x),False{},positive(x,fit)) :
        {B.fill(_,57n,7n,B.high(7n,x)) == B.high(7n,x) : Nat}
      {==}

def opposite(+a: Bool, +c: Cmp) ->
  {Bool.or(Bool.not(a),Cmp.is_ge(c)) == Bool.not(Bool.and(a,Cmp.is_lt(c))) : Bool}:
  match a c:
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}
    case False{} _:
      {==}

def invert(x: Nat) -> {Bool.not(Nat.is_eq(x,0n)) == Nat.is_ne(x,0n) : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

def different(+x: Nat) ->
  {Cmp.is_gt(Nat.cmp(x,0n)) == Nat.is_ne(x,0n) : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

def guard(+k: Mode, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {more(k,word(k,x)) == Nat.is_ne(remaining(k,x),0n) : Bool}:
  match k:
    case Unsigned{}:
      {==}
    case Signed{s}:
      +s = s
      +v = C.word(64n,s,x)
      +b = more(Signed{s},v)
      %invert(B.high(6n,x)) : {b == _ : Bool}
      %U.fixed(6n,57n,s,x,({==},{==}),({==},{==}),C.twice(x,Z.weight(63n),fit)) :
        {b == Bool.not(_) : Bool}
      %Equal.sym(Bool,Z.fits(6n,v),Cmp.is_lt(Z.compare(v,64n)),Z.open_threshold(6n,v)) :
        {b == Bool.not(Bool.and(S.lower_bound(6n,v),_)) : Bool}
      opposite(S.lower_bound(6n,v),Z.compare(v,64n))
    case Local{}:
      %Equal.sym(Bool,Z.high(63n,x),False{},positive(x,fit)) :
        {Cmp.is_gt(Z.order(_,False{},x,0n)) == Nat.is_ne(x,0n) : Bool}
      different(x)

def advance(+n: Nat, +k: Mode, +i: Nat, +x: Nat,
            fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n))) ->
  {run(1n+n,k,i,word(k,x)) ==
   S.choose(S.bit(Nat.is_ne(remaining(k,x),0n)),run(n,k,1n+i,word(k,B.high(7n,x))),S.word(i)) : S.Value}:
  (p,q) = fit
  +v = word(k,x)
  %guard(k,x,p) :
    {run(1n+n,k,i,v) == S.choose(S.bit(_),run(n,k,1n+i,word(k,B.high(7n,x))),S.word(i)) : S.Value}
  %quotient(k,x,q) :
    {run(1n+n,k,i,v) == S.choose(S.bit(more(k,v)),run(n,k,1n+i,_),S.word(i)) : S.Value}
  step(n,k,i,v)

def discard(+k: Mode, +x: Nat) ->
  {B.high(7n,remaining(k,x)) == remaining(k,B.high(7n,x)) : Nat}:
  match k:
    case Unsigned{}:
      {==}
    case Signed{s}:
      {==}
    case Local{}:
      {==}

def stop(+d: Nat, +i: Nat, +rest: S.Value, fit: Z.Below(d,1n)) ->
  {S.choose(S.bit(Nat.is_ne(d,0n)),rest,S.word(i)) == S.word(i) : S.Value}:
  %Equal.sym(Nat,d,0n,C.one(d,fit)) :
    {S.choose(S.bit(Nat.is_ne(_,0n)),rest,S.word(i)) == S.word(i) : S.Value}
  {==}

def select_size(+n: Nat, +d: Nat, +i: Nat, +rest: S.Value,
                ih: {rest == S.word(Nat.add(extra(n,B.high(7n,d)),1n+i)) : S.Value}) ->
  {S.choose(S.bit(Nat.is_ne(d,0n)),rest,S.word(i)) == S.word(Nat.add(extra(1n+n,d),i)) : S.Value}:
  match d:
    case 0n:
      {==}
    case 1n+y:
      %A.right_succ(extra(n,B.high(7n,1n+y)),i) : {rest == S.word(_) : S.Value}
      ih

def recurse(+n: Nat, +spare: Nat, +k: Mode, +i: Nat, +x: Nat,
            valid: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)),
            fit: Z.Below(remaining(k,x),Z.weight(7n+D.bits(n))),
            ih: Z.Below(B.high(7n,x),Z.weight(63n)) ->
                Z.Below(remaining(k,B.high(7n,x)),Z.weight(D.bits(n))) ->
              {run(Nat.add(n,1n+spare),k,1n+i,word(k,B.high(7n,x))) ==
               S.word(Nat.add(extra(n,remaining(k,B.high(7n,x))),1n+i)) : S.Value}) ->
  {run(1n+Nat.add(n,1n+spare),k,i,word(k,x)) ==
   S.word(Nat.add(extra(1n+n,remaining(k,x)),i)) : S.Value}:
  (p,q) = valid
  +m = Nat.add(n,1n+spare)
  +d = remaining(k,x)
  +rest = run(m,k,1n+i,word(k,B.high(7n,x)))
  +goal = S.word(Nat.add(extra(1n+n,d),i))
  +now = run(1n+m,k,i,word(k,x))
  +next = S.choose(S.bit(Nat.is_ne(d,0n)),rest,S.word(i))
  %Equal.sym(S.Value,now,next,advance(m,k,i,x,C.twice(x,Z.weight(63n),p))) :
    {_ == goal : S.Value}
  select_size(n,d,i,rest,
    %Equal.sym(Nat,B.high(7n,d),remaining(k,B.high(7n,x)),discard(k,x)) :
      {rest == S.word(Nat.add(extra(n,_),1n+i)) : S.Value}
    ih(U.decrease(56n,x,q),%discard(k,x) : Z.Below(_,Z.weight(D.bits(n))) D.quotient(7n,D.bits(n),d,fit)))

law count:
  for +n: Nat
  for +spare: Nat
  for +k: Mode
  for +i: Nat
  for +x: Nat
  for valid: Z.Below(x,Z.weight(63n))
  for fit: Z.Below(remaining(k,x),Z.weight(D.bits(n)))
  {run(Nat.add(n,1n+spare),k,i,word(k,x)) ==
   S.word(Nat.add(extra(n,remaining(k,x)),i)) : S.Value}

def count(n,spare,k,i,x,valid,fit):
  match n:
    case 0n:
      +rest = run(spare,k,1n+i,word(k,B.high(7n,x)))
      %Equal.sym(S.Value,run(1n+spare,k,i,word(k,x)),
        S.choose(S.bit(Nat.is_ne(remaining(k,x),0n)),rest,S.word(i)),
        advance(spare,k,i,x,C.twice(x,Z.weight(63n),valid))) : {_ == S.word(i) : S.Value}
      stop(remaining(k,x),i,rest,fit)
    case 1n+j:
      +j = j
      recurse(j,spare,k,i,x,C.twice(x,Z.weight(63n),valid),fit,
        p => q => count(j,spare,k,1n+i,B.high(7n,x),p,q))

def unsigned(+v: Nat) -> S.Value:
  P.paths(v,S.word(1n),S.word(2n),run(10n,Unsigned{},2n,B.high(14n,v)))

def signed(s: Bool, +v: Nat) -> S.Value:
  J.paths(6n,13n,v,S.word(1n),S.word(2n),run(10n,Signed{s},3n,S.signed_shift(v,14n)))

def local(+v: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(v,128n))),S.word(2n),
    S.choose(S.bit(Z.fits(14n,v)),S.word(3n),run(10n,Local{},2n,S.signed_shift(v,7n))))

# The fast paths consume the first two groups. Only the signed
# routine includes the terminating group in its starting count.
def initial(signed: Bool, r: Nat) -> Nat:
  match signed:
    case True{}:
      3n+extra(7n,B.high(7n,r))
    case False{}:
      2n+extra(8n,r)

def paths(+q: Nat, +r: Nat, +signed: Bool, +slow: S.Value, link: {B.high(7n,q) == r : Nat},
          ok: {slow == S.word(initial(signed,r)) : S.Value}) ->
  {P.branches(q,r,S.word(1n),S.word(2n),slow) == S.word(1n+extra(9n,q)) : S.Value}:
  match q r signed:
    case 0n _ _:
      {==}
    case 1n+y 0n _:
      %Equal.sym(Nat,B.high(7n,1n+y),0n,link) : {S.word(2n) == S.word(2n+extra(8n,_)) : S.Value}
      {==}
    case 1n+y 1n+z True{}:
      %Equal.sym(Nat,B.high(7n,1n+y),1n+z,link) : {slow == S.word(2n+extra(8n,_)) : S.Value}
      ok
    case 1n+y 1n+z False{}:
      %Equal.sym(Nat,B.high(7n,1n+y),1n+z,link) : {slow == S.word(2n+extra(8n,_)) : S.Value}
      ok

# Establish the two sizes before unfolding any power of two.
def high_fits(+n: Nat, +width: Nat, +extra: Nat, +total: Nat, +target: Nat, +x: Nat,
              divide: {Nat.add(n,width) == total : Nat}, grow: {Nat.add(width,extra) == target : Nat},
              valid: Z.Below(x,Z.weight(total))) ->
  Z.Below(B.high(n,x),Z.weight(target)):
  %grow : Z.Below(B.high(n,x),Z.weight(_))
  A.filled(False{},width,extra,B.high(n,x),
    D.quotient(n,width,x,%Equal.sym(Nat,Nat.add(n,width),total,divide) : Z.Below(x,Z.weight(_)) valid))

def measured(+n: Nat, +spare: Nat, +k: Mode, +i: Nat, +x: Nat, +v: Nat, +d: Nat,
             budget: {Nat.add(n,1n+spare) == 10n : Nat},
             input: {word(k,x) == v : Nat}, bits: {remaining(k,x) == d : Nat} & {remaining(k,x) == d : Nat},
             valid: Z.Below(x,Z.weight(63n)), fit: Z.Below(d,Z.weight(D.bits(n)))) ->
  {run(10n,k,i,v) == S.word(Nat.add(i,extra(n,d))) : S.Value}:
  (one,two) = bits
  +m = Nat.add(n,1n+spare)
  %budget : {run(_,k,i,v) == S.word(Nat.add(i,extra(n,d))) : S.Value}
  %input : {run(m,k,i,_) == S.word(Nat.add(i,extra(n,d))) : S.Value}
  %A.swap(extra(n,d),i) : {run(m,k,i,word(k,x)) == S.word(_) : S.Value}
  %one : {run(m,k,i,word(k,x)) == S.word(Nat.add(extra(n,_),i)) : S.Value}
  count(n,spare,k,i,x,valid,
    %Equal.sym(Nat,remaining(k,x),d,two) : Z.Below(_,Z.weight(D.bits(n))) fit)

def plain(+x: Nat) ->
  {run(10n,Unsigned{},2n,B.high(14n,B.low(64n,x))) == S.word(2n+extra(8n,B.high(14n,B.low(64n,x)))) : S.Value}:
  +v = B.low(64n,x)
  +r = B.high(14n,v)
  measured(8n,1n,Unsigned{},2n,r,r,r,{==},{==},({==},{==}),
    high_fits(14n,50n,13n,64n,63n,v,{==},{==},B.low_fits(64n,x)),
    high_fits(14n,50n,6n,64n,D.bits(8n),v,{==},{==},B.low_fits(64n,x)))

law unsigned_correct:
  for +x: Nat
  {unsigned(B.low(64n,x)) == S.word(S.count(D.encode(10n,B.low(64n,x)))) : S.Value}

def unsigned_correct(x):
  +x = x
  +v = B.low(64n,x)
  +q = B.high(7n,v)
  +r = B.high(7n,q)
  +slow = run(10n,Unsigned{},2n,r)
  +both = P.branches(q,r,S.word(1n),S.word(2n),slow)
  %Equal.sym(Nat,S.count(D.encode(10n,v)),1n+extra(9n,q),unsigned_size(9n,v)) :
    {unsigned(v) == S.word(_) : S.Value}
  %Equal.sym(S.Value,unsigned(v),both,P.split(v,S.word(1n),S.word(2n),slow)) :
    {_ == S.word(1n+extra(9n,q)) : S.Value}
  paths(q,r,False{},slow,{==},plain(x))

def arithmetic64(+k: Nat, +n: Nat, +s: Bool, +x: Nat,
                 dims: {Nat.add(k,n) == 63n : Nat} & {Nat.add(k,n) == 63n : Nat},
                 width: {Nat.add(k,1n+n) == 64n : Nat},
                 live: {1n+n == Nat.sub(64n,k) : Nat}, fit: Z.Below(x,Z.weight(63n))) ->
  {S.signed_shift(C.word(64n,s,x),k) == C.word(64n,s,B.high(k,x)) : Nat}:
  (p,q) = dims
  +v = C.word(64n,s,x)
  %live : {B.fill(Z.high(63n,v),_,k,B.high(k,v)) == C.word(64n,s,B.high(k,x)) : Nat}
  %p : {B.fill(Z.high(_,v),1n+n,k,B.high(k,v)) == C.word(64n,s,B.high(k,x)) : Nat}
  %width : {B.fill(Z.high(Nat.add(k,n),C.word(_,s,x)),1n+n,k,B.high(k,C.word(_,s,x))) ==
            C.word(_,s,B.high(k,x)) : Nat}
  C.shift_by(k,n,s,x,C.twice(x,Z.weight(Nat.add(k,n)),
    %Equal.sym(Nat,Nat.add(k,n),63n,q) : Z.Below(x,Z.weight(_)) fit))

def arithmetic(+s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {S.signed_shift(C.word(64n,s,x),14n) == C.word(64n,s,B.high(14n,x)) : Nat}:
  arithmetic64(14n,49n,s,x,({==},{==}),{==},{==},fit)

def negative(+s: Bool, +x: Nat, valid: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)),
             fit: Z.Below(x,Z.weight(63n))) ->
  {run(10n,Signed{s},3n,S.signed_shift(C.word(64n,s,x),14n)) == S.word(3n+extra(7n,B.high(20n,x))) : S.Value}:
  (p,q) = valid
  +v = C.word(64n,s,x)
  +r = B.high(14n,x)
  +d = B.high(20n,x)
  measured(7n,2n,Signed{s},3n,r,S.signed_shift(v,14n),d,{==},
    Equal.sym(Nat,S.signed_shift(v,14n),C.word(64n,s,r),arithmetic(s,x,p)),({==},{==}),
    high_fits(14n,49n,14n,63n,63n,x,{==},{==},q),
    high_fits(20n,43n,6n,63n,D.bits(7n),x,{==},{==},fit))

def signed_count(+s: Bool, +x: Nat, valid: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)),
                 fit: Z.Below(x,Z.weight(63n))) ->
  {signed(s,C.word(64n,s,x)) == S.word(S.count(T.encode(10n,s,x))) : S.Value}:
  (p,z) = valid
  +v = C.word(64n,s,x)
  +q = B.high(6n,x)
  +r = B.high(13n,x)
  +slow = run(10n,Signed{s},3n,S.signed_shift(v,14n))
  +both = P.branches(q,r,S.word(1n),S.word(2n),slow)
  %Equal.sym(Nat,S.count(T.encode(10n,s,x)),1n+extra(9n,q),signed_size(9n,s,x)) :
    {signed(s,v) == S.word(_) : S.Value}
  %Equal.sym(S.Value,signed(s,v),both,J.split(s,x,S.word(1n),S.word(2n),slow,C.twice(x,Z.weight(63n),p))) :
    {_ == S.word(1n+extra(9n,q)) : S.Value}
  paths(q,r,True{},slow,{==},negative(s,x,C.twice(x,Z.weight(63n),z),fit))

law signed_correct:
  for +x: Nat
  {signed(B.test(63n,x),B.low(64n,x)) == S.word(S.count(T.bytes(x))) : S.Value}

def signed_correct(x):
  +x = x
  +s = B.test(63n,x)
  +y = C.word(64n,s,x)
  %C.inverse(64n,s,x) : {signed(s,_) == S.word(S.count(T.bytes(x))) : S.Value}
  signed_count(s,y,C.twice(y,Z.weight(63n),C.magnitude(63n,x)),C.magnitude(63n,x))

# Negative inputs take the first return in wb_local_len, so the exact
# contract distinguishes them from valid nonnegative local indices.
def local_size(+v: Nat) -> Nat:
  Bool.pick(Nat,Z.high(63n,v),2n,1n+S.count(D.encode(10n,v)))

def local_paths(+q: Nat, +r: Nat, +slow: S.Value, link: {B.high(7n,q) == r : Nat},
                ok: {slow == S.word(2n+extra(9n,q)) : S.Value}) ->
  {P.branches(q,r,S.word(2n),S.word(3n),slow) == S.word(2n+extra(9n,q)) : S.Value}:
  match q r:
    case 0n _:
      {==}
    case 1n+y 0n:
      %Equal.sym(Nat,B.high(7n,1n+y),0n,link) : {S.word(3n) == S.word(3n+extra(8n,_)) : S.Value}
      {==}
    case 1n+y 1n+z:
      ok

def index_loop(+x: Nat) ->
  {run(10n,Local{},2n,B.high(7n,B.low(64n,x))) == S.word(2n+extra(9n,B.high(7n,B.low(64n,x)))) : S.Value}:
  +v = B.low(64n,x)
  +q = B.high(7n,v)
  measured(9n,0n,Local{},2n,q,q,q,{==},{==},({==},{==}),
    high_fits(7n,57n,6n,64n,63n,v,{==},{==},B.low_fits(64n,x)),
    high_fits(7n,57n,6n,64n,D.bits(9n),v,{==},{==},B.low_fits(64n,x)))

def nonnegative(+x: Nat) ->
  {P.paths(B.low(64n,x),S.word(2n),S.word(3n),run(10n,Local{},2n,B.high(7n,B.low(64n,x)))) ==
   S.word(1n+S.count(D.encode(10n,B.low(64n,x)))) : S.Value}:
  +v = B.low(64n,x)
  +q = B.high(7n,v)
  +r = B.high(7n,q)
  +slow = run(10n,Local{},2n,q)
  +a = P.paths(v,S.word(2n),S.word(3n),slow)
  +b = P.branches(q,r,S.word(2n),S.word(3n),slow)
  %Equal.sym(Nat,S.count(D.encode(10n,v)),1n+extra(9n,q),unsigned_size(9n,v)) :
    {a == S.word(1n+_) : S.Value}
  %Equal.sym(S.Value,a,b,P.split(v,S.word(2n),S.word(3n),slow)) :
    {_ == S.word(2n+extra(9n,q)) : S.Value}
  local_paths(q,r,slow,{==},index_loop(x))

def index(+sign: Bool, +v: Nat,
          ok: {P.paths(v,S.word(2n),S.word(3n),run(10n,Local{},2n,B.high(7n,v))) ==
               S.word(1n+S.count(D.encode(10n,v))) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(Z.order(sign,False{},v,128n))),S.word(2n),
      S.choose(S.bit(Bool.or(sign,Bool.not(Z.high(14n,v)))),S.word(3n),
        run(10n,Local{},2n,B.fill(sign,57n,7n,B.high(7n,v))))) ==
   S.word(Bool.pick(Nat,sign,2n,1n+S.count(D.encode(10n,v)))) : S.Value}:
  match sign:
    case True{}:
      {==}
    case False{}:
      ok

law local_correct:
  for +x: Nat
  {local(B.low(64n,x)) == S.word(local_size(B.low(64n,x))) : S.Value}

def local_correct(x):
  +x = x
  +v = B.low(64n,x)
  index(Z.high(63n,v),v,nonnegative(x))
