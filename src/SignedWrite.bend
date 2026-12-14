import Base
import ./Bits.bend as B
import ./Complement.bend as C
import ./Groups.bend as F
import ./Leb.bend as D
import ./LebWrite.bend as P
import ./Mask.bend as M
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as U
import ./Sleb.bend as T

# Each branch uses Goose's checked narrowing conversion. The short
# circuit operators return a Value and may skip their right operand.
def guard(+q: S.Value, +b: S.Value, k: Nat) -> S.Value:
  +sign = S.binary(S.BitAnd{64n},S.Exact{},b,S.word(64n))
  S.binary(S.Or{},S.Exact{},
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},q,S.word(0n)),
      S.binary(S.Eq{},S.Exact{},sign,S.word(0n))),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},q,S.boundary(True{},k)),
      S.binary(S.Ne{},S.Exact{},sign,S.word(0n))))

def write(+out: S.Value, +b: S.Value, +q: S.Value, done: S.Value) -> S.Value:
  S.bind(done, +d => S.choose(d,
    S.apply(~S.push,out,S.apply(~S.checked_narrow,S.word(8n),b)),
    S.bind(S.apply(~S.push,out,S.apply(~S.checked_narrow,S.word(8n),
      S.binary(S.BitOr{64n},S.Exact{},b,S.word(128n)))),+next => S.apply(~S.pair,next,q))))

def unfold(out: S.Value, +value: S.Value, k: Nat) -> S.Value:
  S.bind(S.binary(S.BitAnd{64n},S.Exact{},value,S.word(127n)),+b =>
    S.bind(S.apply(~S.shr_signed,value,S.word(7n)),+q =>
      write(out,b,q,guard(q,b,k))))

def expanded(out: S.Value, +v: Nat, k: Nat) -> S.Value:
  +b = S.word(B.masked(64n,v,127n))
  +q = S.word(S.signed_shift(v,7n))
  write(out,b,q,guard(q,b,k))

def expand(+out: S.Value, +v: Nat, +k: Nat) ->
  {unfold(out,S.word(v),k) == expanded(out,v,k) : S.Value}:
  {==}

def run(n: Nat, out: S.Value, value: S.Value) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+i:
      S.resume(unfold(out,value,0n), +next => +q => run(i,next,q))

def both(+a: Bool, +b: Bool) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def logic(+zero: Bool, +minus: Bool, +b: Bool) ->
  {S.binary(S.Or{},S.Exact{},
     S.binary(S.And{},S.Exact{},S.bit(zero),S.bit(Bool.not(b))),
     S.binary(S.And{},S.Exact{},S.bit(minus),S.bit(b))) ==
   S.bit(Bool.or(Bool.and(zero,Bool.not(b)),Bool.and(minus,b))) : S.Value}:
  match zero minus b:
    case True{} _ False{}:
      {==}
    case True{} True{} True{}:
      {==}
    case True{} False{} True{}:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} _:
      {==}

def test(+q: Nat, +lo: Nat, k: Nat) -> S.Value:
  +b = Nat.is_ne(B.masked(64n,lo,64n),0n)
  +a = Nat.is_eq(q,0n)
  +neg = S.negative_equal(k,q)
  S.bit(Bool.or(Bool.and(a,Bool.not(b)),Bool.and(neg,b)))

def comparison(+q: Nat, +lo: Nat, +k: Nat) ->
  {guard(S.word(q),S.word(lo),k) == test(q,lo,k) : S.Value}:
  +b = B.masked(64n,lo,64n)
  +a = Nat.is_eq(q,0n)
  +neg = S.negative_equal(k,q)
  %F.same(b) : {S.binary(S.Or{},S.Exact{},
    S.binary(S.And{},S.Exact{},S.bit(a),S.bit(_)),
    S.binary(S.And{},S.Exact{},S.bit(neg),S.bit(Nat.is_ne(b,0n)))) == test(q,lo,k) : S.Value}
  logic(a,neg,Nat.is_ne(b,0n))

def constant(+q: Nat, +lo: Nat, +k: Nat, +n: Nat,
             eq: {S.negative_equal(k,q) == Nat.is_eq(q,Z.mask(n)) : Bool}) ->
  {test(q,lo,k) == S.bit(U.last(n,q,lo)) : S.Value}:
  +b = Nat.is_ne(B.masked(64n,lo,64n),0n)
  +a = Nat.is_eq(q,0n)
  %eq : {test(q,lo,k) == S.bit(Bool.or(Bool.and(a,Bool.not(b)),Bool.and(_,b))) : S.Value}
  {==}

def stop(+q: Nat, +lo: Nat) ->
  {guard(S.word(q),S.word(lo),0n) == S.bit(U.last(64n,q,lo)) : S.Value}:
  Equal.trans(S.Value,guard(S.word(q),S.word(lo),0n),test(q,lo,0n),S.bit(U.last(64n,q,lo)),
    comparison(q,lo,0n),constant(q,lo,0n,64n,U.minus_one(q)))

def result(xs: List<&2,Nat>, ys: List<&2,Nat>, lo: Nat, q: Nat, more: Nat) -> S.Value:
  match more:
    case 0n:
      S.Good{S.Buffer{xs,S.append(ys,lo)}}
    case 1n+y:
      S.Good{S.Pair{S.Buffer{xs,S.append(ys,128n+lo)},S.Word{q}}}

def byte(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +v: Nat, +q: Nat, +more: Nat) ->
  {write(S.Good{S.Buffer{xs,ys}},S.word(B.masked(64n,v,127n)),S.word(q),S.bit(Nat.is_eq(more,0n))) ==
    result(xs,ys,B.low(7n,v),q,more) : S.Value}:
  match more:
    case 0n:
      %F.digit(v) : {S.apply(~S.push,S.Good{S.Buffer{xs,ys}},
         S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,v,127n)})) ==
         S.apply(~S.push,S.Good{S.Buffer{xs,ys}},_) : S.Value}
      {==}
    case 1n+i:
      +b = P.marked(v)
      +out : S.Value = S.Good{S.Buffer{xs,ys}}
      %F.continuation(v) :
        {S.bind(S.apply(~S.push,out,b),+next => S.apply(~S.pair,next,S.word(q))) ==
         S.bind(S.apply(~S.push,out,_),+next => S.apply(~S.pair,next,S.word(q))) : S.Value}
      {==}

def decision(+s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {guard(S.word(C.word(64n,s,B.high(7n,x))),S.word(B.masked(64n,C.word(64n,s,x),127n)),0n) ==
   S.bit(Nat.is_eq(B.high(6n,x),0n)) : S.Value}:
  +q = C.word(64n,s,B.high(7n,x))
  +v = C.word(64n,s,x)
  +lo = B.masked(64n,v,127n)
  +goal = S.bit(Nat.is_eq(B.high(6n,x),0n))
  %Equal.sym(S.Value,guard(S.word(q),S.word(lo),0n),S.bit(U.last(64n,q,lo)),stop(q,lo)) :
    {_ == goal : S.Value}
  %Equal.sym(Nat,lo,B.low(7n,v),M.low_mask(7n,57n,v)) : {S.bit(U.last(64n,q,_)) == goal : S.Value}
  %Equal.sym(Nat,B.low(7n,v),C.word(7n,s,x),C.lower(7n,57n,s,x)) : {S.bit(U.last(64n,q,_)) == goal : S.Value}
  %U.done(56n,s,x,fit) : {S.bit(U.last(64n,q,C.word(7n,s,x))) == S.bit(_) : S.Value}
  {==}

def arithmetic(+s: Bool, +x: Nat, p: Z.Below(x,Z.weight(63n))) ->
  {S.signed_shift(C.word(64n,s,x),7n) == C.word(64n,s,B.high(7n,x)) : Nat}:
  C.shift(56n,s,x,C.twice(x,Z.weight(63n),p))

def route(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +v: Nat, +q: Nat, +d: Nat, +k: Nat, +digit: Nat,
          eq: {B.low(7n,v) == digit : Nat},
          shift: {S.signed_shift(v,7n) == q : Nat},
          ok: {guard(S.word(q),S.word(B.masked(64n,v,127n)),k) == S.bit(Nat.is_eq(d,0n)) : S.Value}) ->
  {unfold(S.Good{S.Buffer{xs,ys}},S.word(v),k) == result(xs,ys,digit,q,d) : S.Value}:
  +lo = S.word(B.masked(64n,v,127n))
  +goal = result(xs,ys,B.low(7n,v),q,d)
  +out : S.Value = S.Good{S.Buffer{xs,ys}}
  %eq : {unfold(out,S.word(v),k) == result(xs,ys,_,q,d) : S.Value}
  %Equal.sym(S.Value,unfold(out,S.word(v),k),expanded(out,v,k),expand(out,v,k)) :
    {_ == goal : S.Value}
  %Equal.sym(Nat,S.signed_shift(v,7n),q,shift) :
    {write(out,lo,S.word(_),guard(S.word(_),lo,k)) == goal : S.Value}
  %Equal.sym(S.Value,guard(S.word(q),lo,k),S.bit(Nat.is_eq(d,0n)),ok) :
    {write(out,lo,S.word(q),_) == goal : S.Value}
  byte(xs,ys,v,q,d)

def iteration(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +s: Bool, +x: Nat,
              fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n))) ->
  {unfold(S.Good{S.Buffer{xs,ys}},S.word(C.word(64n,s,x)),0n) ==
   result(xs,ys,C.word(7n,s,x),C.word(64n,s,B.high(7n,x)),B.high(6n,x)) : S.Value}:
  (p,r) = fit
  +v = C.word(64n,s,x)
  +q = C.word(64n,s,B.high(7n,x))
  +d = B.high(6n,x)
  route(xs,ys,v,q,d,0n,C.word(7n,s,x),C.lower(7n,57n,s,x),arithmetic(s,x,p),decision(s,x,r))

def advance(+n: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +s: Bool, +x: Nat, +d: Nat,
            eq: {B.high(6n,x) == d : Nat}, fit: T.Fits(1n+n,x),
            ih: T.Fits(n,B.high(7n,x)) ->
              {run(n,S.Good{S.Buffer{xs,S.append(ys,128n+C.word(7n,s,x))}},S.word(C.word(64n,s,B.high(7n,x)))) ==
               S.Good{S.Buffer{xs,S.concat(S.append(ys,128n+C.word(7n,s,x)),T.encode(n,s,B.high(7n,x)))}} : S.Value}) ->
  {S.resume(result(xs,ys,C.word(7n,s,x),C.word(64n,s,B.high(7n,x)),d), +buf => +v => run(n,buf,v)) ==
    S.Good{S.Buffer{xs,S.concat(ys,D.emit(C.word(7n,s,x),d,T.encode(n,s,B.high(7n,x))))}} : S.Value}:
  match d:
    case 0n:
      +lo = C.word(7n,s,x)
      %P.last(ys,lo) :
        {S.Good{S.Buffer{xs,S.append(ys,lo)}} == S.Good{S.Buffer{xs,_}} : S.Value}
      {==}
    case 1n+y:
      +q = B.high(7n,x)
      +b = C.word(7n,s,x)
      %P.more(ys,128n+b,T.encode(n,s,q)) :
        {run(n,S.Good{S.Buffer{xs,S.append(ys,128n+b)}},S.word(C.word(64n,s,q))) ==
         S.Good{S.Buffer{xs,_}} : S.Value}
      ih(T.remaining(n,x,y,eq,fit))

def transfer(+n: Nat, +out: S.Value, +v: S.Value, +end: S.Value, +goal: S.Value,
             step: {unfold(out,v,0n) == end : S.Value},
             done: {S.resume(end, +buf => +q => run(n,buf,q)) == goal : S.Value}) ->
  {run(1n+n,out,v) == goal : S.Value}:
  %Equal.sym(S.Value,unfold(out,v,0n),end,step) :
    {S.resume(_, +buf => +q => run(n,buf,q)) == goal : S.Value}
  done

def use_bound(+n: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +s: Bool, +x: Nat,
              fit: T.Fits(1n+n,x), valid: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)),
              ih: Z.Below(B.high(7n,x),Z.weight(63n)) -> T.Fits(n,B.high(7n,x)) ->
                {run(n,S.Good{S.Buffer{xs,S.append(ys,128n+C.word(7n,s,x))}},S.word(C.word(64n,s,B.high(7n,x)))) ==
                 S.Good{S.Buffer{xs,S.concat(S.append(ys,128n+C.word(7n,s,x)),T.encode(n,s,B.high(7n,x)))}} : S.Value}) ->
  {run(1n+n,S.Good{S.Buffer{xs,ys}},S.word(C.word(64n,s,x))) ==
   S.Good{S.Buffer{xs,S.concat(ys,T.encode(1n+n,s,x))}} : S.Value}:
  (p,r) = valid
  +end = result(xs,ys,C.word(7n,s,x),C.word(64n,s,B.high(7n,x)),B.high(6n,x))
  +goal : S.Value = S.Good{S.Buffer{xs,S.concat(ys,T.encode(1n+n,s,x))}}
  transfer(n,S.Good{S.Buffer{xs,ys}},S.word(C.word(64n,s,x)),end,goal,
    iteration(xs,ys,s,x,C.twice(x,Z.weight(63n),p)),
    advance(n,xs,ys,s,x,B.high(6n,x),{==},fit,ih(U.decrease(56n,x,r))))

law loop:
  for +n: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +s: Bool
  for +x: Nat
  for valid: Z.Below(x,Z.weight(63n))
  for fit: T.Fits(n,x)
  {run(n,S.Good{S.Buffer{xs,ys}},S.word(C.word(64n,s,x))) ==
   S.Good{S.Buffer{xs,S.concat(ys,T.encode(n,s,x))}} : S.Value}

def loop(n,xs,ys,s,x,valid,fit):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      use_bound(i,xs,ys,s,x,fit,C.twice(x,Z.weight(63n),valid),
        p => r => loop(i,xs,S.append(ys,128n+C.word(7n,s,x)),s,B.high(7n,x),p,r))

# The two fast paths check signed ranges directly, unlike the loop's
# inspection of the sign bit and the shifted value.
def predicate(k: Nat, v: Nat, upper: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},
    S.binary(S.SignedGe{},S.Exact{},S.word(v),S.boundary(True{},k)),upper)

def small(v: Nat) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},S.word(v),S.word(64n))

def medium(v: Nat) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},S.word(v),S.power(13n))

def paths(k: Nat, n: Nat, +v: Nat, a: S.Value, b: S.Value, c: S.Value) -> S.Value:
  S.choose(predicate(k,v,small(v)),a,S.choose(predicate(n,v,medium(v)),b,c))

def upper(+v: Nat) -> {small(v) == S.bit(Z.fits(6n,v)) : S.Value}:
  %Z.open_threshold(6n,v) : {S.bit(_) == S.bit(Z.fits(6n,v)) : S.Value}
  {==}

def simplify(+k: Nat, +v: Nat, +high: S.Value, ok: {high == S.bit(Z.fits(k,v)) : S.Value}) ->
  {predicate(k,v,high) == S.bit(U.test(k,v)) : S.Value}:
  %Equal.sym(S.Value,high,S.bit(Z.fits(k,v)),ok) :
    {predicate(k,v,_) == S.bit(U.test(k,v)) : S.Value}
  both(S.lower_bound(k,v),Z.fits(k,v))

def condition(+k: Nat, +v: Nat, +high: S.Value, +q: Nat,
              ok: {high == S.bit(Z.fits(k,v)) : S.Value},
              cmp: {U.test(k,v) == Nat.is_eq(q,0n) : Bool}) ->
  {predicate(k,v,high) == S.bit(Nat.is_eq(q,0n)) : S.Value}:
  %cmp : {predicate(k,v,high) == S.bit(_) : S.Value}
  simplify(k,v,high,ok)

def low(+s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {predicate(6n,C.word(64n,s,x),small(C.word(64n,s,x))) == S.bit(Nat.is_eq(B.high(6n,x),0n)) : S.Value}:
  +v = C.word(64n,s,x)
  condition(6n,v,small(v),B.high(6n,x),upper(v),U.fixed(6n,57n,s,x,({==},{==}),({==},{==}),C.twice(x,Z.weight(63n),fit)))

def high(+s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {predicate(13n,C.word(64n,s,x),medium(C.word(64n,s,x))) == S.bit(Nat.is_eq(B.high(13n,x),0n)) : S.Value}:
  +v = C.word(64n,s,x)
  condition(13n,v,medium(v),B.high(13n,x),{==},U.fixed(13n,50n,s,x,({==},{==}),({==},{==}),C.twice(x,Z.weight(63n),fit)))

def reduce(+k: Nat, +n: Nat, +v: Nat, +q: Nat, +r: Nat, +a: S.Value, +b: S.Value, +c: S.Value,
           l: {predicate(k,v,small(v)) == S.bit(Nat.is_eq(q,0n)) : S.Value},
           h: {predicate(n,v,medium(v)) == S.bit(Nat.is_eq(r,0n)) : S.Value}) ->
  {paths(k,n,v,a,b,c) == P.branches(q,r,a,b,c) : S.Value}:
  %l : {paths(k,n,v,a,b,c) == S.choose(_,a,S.choose(S.bit(Nat.is_eq(r,0n)),b,c)) : S.Value}
  %h : {paths(k,n,v,a,b,c) == S.choose(predicate(k,v,small(v)),a,S.choose(_,b,c)) : S.Value}
  {==}

def split(+s: Bool, +x: Nat, +a: S.Value, +b: S.Value, +c: S.Value,
          fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n))) ->
  {paths(6n,13n,C.word(64n,s,x),a,b,c) == P.branches(B.high(6n,x),B.high(13n,x),a,b,c) : S.Value}:
  (p,q) = fit
  reduce(6n,13n,C.word(64n,s,x),B.high(6n,x),B.high(13n,x),a,b,c,low(s,x,p),high(s,x,q))

def choose(+xs: List<&2,Nat>, +s: Bool, +x: Nat, +a: S.Value, +b: S.Value, +c: S.Value,
           first: {a == S.Good{S.Buffer{xs,[C.word(7n,s,x)]}} : S.Value},
           second: {b == S.Good{S.Buffer{xs,[128n+C.word(7n,s,x),C.word(7n,s,B.high(7n,x))]}} : S.Value},
           rest: {c == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}) ->
  {P.branches(B.high(6n,x),B.high(13n,x),a,b,c) == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}:
  P.choose(xs,Nil{},C.word(7n,s,x),C.word(7n,s,B.high(7n,x)),B.high(6n,x),B.high(13n,x),
    T.encode(8n,s,B.high(14n,x)),a,b,c,p => first,p => second,rest)

def digit(v: Nat) -> S.Value:
  S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,v,127n)})

def one(xs: List<&2,Nat>, v: Nat) -> S.Value:
  S.apply(~S.push,S.buffer(xs),digit(v))

def two(xs: List<&2,Nat>, +v: Nat) -> S.Value:
  P.array(S.buffer(xs),P.marked(v),digit(S.signed_shift(v,7n)))

def first(+xs: List<&2,Nat>, +s: Bool, +x: Nat) ->
  {one(xs,C.word(64n,s,x)) == S.Good{S.Buffer{xs,[C.word(7n,s,x)]}} : S.Value}:
  +v = C.word(64n,s,x)
  %C.lower(7n,57n,s,x) : {one(xs,v) == S.Good{S.Buffer{xs,[_]}} : S.Value}
  %F.digit(v) : {one(xs,v) == S.apply(~S.push,S.buffer(xs),_) : S.Value}
  {==}

def other(+s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {digit(S.signed_shift(C.word(64n,s,x),7n)) == S.word(C.word(7n,s,B.high(7n,x))) : S.Value}:
  +v = C.word(64n,s,x)
  +a = B.high(7n,x)
  +q = C.word(64n,s,a)
  %C.lower(7n,57n,s,a) : {digit(S.signed_shift(v,7n)) == S.word(_) : S.Value}
  %Equal.sym(Nat,S.signed_shift(v,7n),q,arithmetic(s,x,fit)) :
    {digit(_) == S.word(B.low(7n,q)) : S.Value}
  F.digit(q)

def second(+xs: List<&2,Nat>, +s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n))) ->
  {two(xs,C.word(64n,s,x)) == S.Good{S.Buffer{xs,[128n+C.word(7n,s,x),C.word(7n,s,B.high(7n,x))]}} : S.Value}:
  +v = C.word(64n,s,x)
  +hi = C.word(7n,s,B.high(7n,x))
  %C.lower(7n,57n,s,x) : {two(xs,v) == S.Good{S.Buffer{xs,[128n+_,hi]}} : S.Value}
  %F.continuation(v) : {two(xs,v) == P.array(S.buffer(xs),_,S.word(hi)) : S.Value}
  %other(s,x,fit) : {two(xs,v) == P.array(S.buffer(xs),P.marked(v),_) : S.Value}
  {==}

def whole(+n: Nat, +xs: List<&2,Nat>, +s: Bool, +x: Nat, valid: Z.Below(x,Z.weight(63n)), fit: T.Fits(n,x)) ->
  {run(n,S.buffer(xs),S.word(C.word(64n,s,x))) == S.Good{S.Buffer{xs,T.encode(n,s,x)}} : S.Value}:
  loop(n,xs,Nil{},s,x,valid,fit)

def direct(+xs: List<&2,Nat>, +s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)),
           space: T.Fits(10n,x)) ->
  {P.branches(B.high(6n,x),B.high(13n,x),one(xs,C.word(64n,s,x)),two(xs,C.word(64n,s,x)),
    run(10n,S.buffer(xs),S.word(C.word(64n,s,x)))) == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}:
  (p,q) = fit
  +v = C.word(64n,s,x)
  choose(xs,s,x,one(xs,v),two(xs,v),run(10n,S.buffer(xs),S.word(v)),
    first(xs,s,x),second(xs,s,x,p),whole(10n,xs,s,x,q,space))

def merge(+xs: List<&2,Nat>, +s: Bool, +x: Nat, fit: Z.Below(x,Z.weight(63n)) & Z.Below(x,Z.weight(63n)),
          space: T.Fits(10n,x)) ->
  {paths(6n,13n,C.word(64n,s,x),one(xs,C.word(64n,s,x)),two(xs,C.word(64n,s,x)),run(10n,S.buffer(xs),S.word(C.word(64n,s,x)))) == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}:
  (p,q) = fit
  +v = C.word(64n,s,x)
  +a = one(xs,v)
  +b = two(xs,v)
  +c = run(10n,S.buffer(xs),S.word(v))
  Equal.trans(S.Value,paths(6n,13n,v,a,b,c),P.branches(B.high(6n,x),B.high(13n,x),a,b,c),
    S.Good{S.Buffer{xs,T.encode(10n,s,x)}},split(s,x,a,b,c,C.twice(x,Z.weight(63n),p)),
    direct(xs,s,x,C.twice(x,Z.weight(63n),q),space))

def replace(+k: Nat, +n: Nat, +xs: List<&2,Nat>, +v: Nat, +w: Nat, +expected: S.Value, eq: {v == w : Nat},
            ok: {paths(k,n,v,one(xs,v),two(xs,v),run(10n,S.buffer(xs),S.word(v))) == expected : S.Value}) ->
  {paths(k,n,w,one(xs,w),two(xs,w),run(10n,S.buffer(xs),S.word(w))) == expected : S.Value}:
  %eq : {paths(k,n,_,one(xs,_),two(xs,_),run(10n,S.buffer(xs),S.word(_))) == expected : S.Value}
  ok

law correct:
  for +xs: List<&2,Nat>
  for +x: Nat
  {paths(6n,13n,B.low(64n,x),one(xs,B.low(64n,x)),two(xs,B.low(64n,x)),run(10n,S.buffer(xs),S.word(B.low(64n,x)))) == S.Good{S.Buffer{xs,T.encode(10n,B.test(63n,x),C.word(64n,B.test(63n,x),x))}} : S.Value}

def correct(xs,x):
  +x = x
  +s = B.test(63n,x)
  +m = C.word(64n,s,x)
  replace(6n,13n,xs,C.word(64n,s,m),B.low(64n,x),S.Good{S.Buffer{xs,T.encode(10n,B.test(63n,x),C.word(64n,B.test(63n,x),x))}},C.inverse(64n,s,x),
    merge(xs,s,m,C.twice(m,Z.weight(63n),C.magnitude(63n,x)),T.capacity(x)))
