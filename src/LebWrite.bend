import Base
import ./Bits.bend as B
import ./Groups.bend as F
import ./Leb.bend as D
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The loop operates on an arbitrary buffer, including bytes already
# appended during earlier iterations. Every narrowing remains checked.
def write(buffer: S.Value, +byte: S.Value, +q: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.Ne{},S.Exact{},q,S.word(0n)),
    S.binary(S.BitOr{8n},S.Exact{},byte,S.word(128n)),byte),
    +b => S.bind(S.apply(~S.push,buffer,b),
      +out => S.choose(S.binary(S.Eq{},S.Exact{},q,S.word(0n)),out,S.apply(~S.pair,out,q))))

def step(buffer: S.Value, +value: S.Value) -> S.Value:
  S.bind(S.apply(~S.checked_narrow,S.word(8n),
    S.binary(S.BitAnd{64n},S.Exact{},value,S.word(127n))),
    +b => S.bind(S.apply(~S.shr,value,S.word(7n)),+q => write(buffer,b,q)))

def run(n: Nat, buffer: S.Value, value: S.Value) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+i:
      S.resume(step(buffer,value), +out => +q => run(i,out,q))

def result(xs: List<&2,Nat>, ys: List<&2,Nat>, lo: Nat, q: Nat) -> S.Value:
  match q:
    case 0n:
      S.Good{S.Buffer{xs,S.append(ys,lo)}}
    case 1n+j:
      S.Good{S.Pair{S.Buffer{xs,S.append(ys,128n+lo)},S.Word{1n+j}}}

def flag(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +lo: Nat, +q: Nat, fit: Z.Below(lo,128n)) ->
  {write(S.Good{S.Buffer{xs,ys}},S.word(lo),S.word(q)) == result(xs,ys,lo,q) : S.Value}:
  match q:
    case 0n:
      {==}
    case 1n+j:
      +j = j
      %F.tag(0n,lo,fit) :
        {write(S.Good{S.Buffer{xs,ys}},S.word(lo),S.word(1n+j)) ==
          S.Good{S.Pair{S.Buffer{xs,S.append(ys,_)},S.Word{1n+j}}} : S.Value}
      {==}

def iteration(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat) ->
  {step(S.Good{S.Buffer{xs,ys}},S.word(x)) == result(xs,ys,B.low(7n,x),B.high(7n,x)) : S.Value}:
  +b = S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,x,127n)})
  +buffer : S.Value = S.Good{S.Buffer{xs,ys}}
  %Equal.sym(S.Value,b,S.word(B.low(7n,x)),F.digit(x)) :
    {S.bind(_, +byte => write(buffer,byte,S.word(B.high(7n,x)))) ==
      result(xs,ys,B.low(7n,x),B.high(7n,x)) : S.Value}
  flag(xs,ys,B.low(7n,x),B.high(7n,x),B.low_fits(7n,x))

def last(ys: List<&2,Nat>, b: Nat) -> {S.append(ys,b) == S.concat(ys,[b]) : List<&2,Nat>}:
  match ys:
    case Nil{}:
      {==}
    case h <> t:
      %last(t,b) : {h <> S.append(t,b) == h <> _ : List<&2,Nat>}
      {==}

def more(ys: List<&2,Nat>, b: Nat, tail: List<&2,Nat>) ->
  {S.concat(S.append(ys,b),tail) == S.concat(ys,b <> tail) : List<&2,Nat>}:
  match ys:
    case Nil{}:
      {==}
    case h <> t:
      %more(t,b,tail) : {h <> S.concat(S.append(t,b),tail) == h <> _ : List<&2,Nat>}
      {==}

def advance(+n: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +lo: Nat, +q: Nat,
    fit: Z.Below(q,Z.weight(D.bits(n))),
    ih: D.Fits(n,q) ->
        {run(n,S.Good{S.Buffer{xs,S.append(ys,128n+lo)}},S.word(q)) ==
         S.Good{S.Buffer{xs,S.concat(S.append(ys,128n+lo),D.encode(n,q))}} : S.Value}) ->
  {S.resume(result(xs,ys,lo,q), +buf => +v => run(n,buf,v)) ==
    S.Good{S.Buffer{xs,S.concat(ys,D.emit(lo,q,D.encode(n,q)))}} : S.Value}:
  match q:
    case 0n:
      %last(ys,lo) :
        {S.Good{S.Buffer{xs,S.append(ys,lo)}} == S.Good{S.Buffer{xs,_}} : S.Value}
      {==}
    case 1n+y:
      +y = y
      %more(ys,128n+lo,D.encode(n,1n+y)) :
        {run(n,S.Good{S.Buffer{xs,S.append(ys,128n+lo)}},S.word(1n+y)) == S.Good{S.Buffer{xs,_}} : S.Value}
      ih(D.remaining(n,y,fit))

law loop:
  for +n: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +x: Nat
  for fit: D.Fits(n,x)
  {run(n,S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,D.encode(n,x))}} : S.Value}

def loop(n,xs,ys,x,fit):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      +lo = B.low(7n,x)
      +q = B.high(7n,x)
      +init = step(S.Good{S.Buffer{xs,ys}},S.word(x))
      %Equal.sym(S.Value,init,result(xs,ys,lo,q),iteration(xs,ys,x)) :
        {S.resume(_, +buf => +v => run(i,buf,v)) == S.Good{S.Buffer{xs,S.concat(ys,D.encode(1n+i,x))}} : S.Value}
      advance(i,xs,ys,lo,q,D.quotient(7n,D.bits(i),x,fit),p => loop(i,xs,S.append(ys,128n+lo),q,p))

# Dispatch using exactly the two unsigned comparisons of the source.
# The same conditional proofs can discharge the compiled fast paths.
def paths(+x: Nat, a: S.Value, b: S.Value, c: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_lt(x,128n)),a,S.choose(S.bit(Bool.not(Z.high(14n,x))),b,c))

def branches(+q: Nat, +r: Nat, a: S.Value, b: S.Value, c: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_eq(q,0n)),a,S.choose(S.bit(Nat.is_eq(r,0n)),b,c))

def split(+x: Nat, +a: S.Value, +b: S.Value, +c: S.Value) ->
  {paths(x,a,b,c) == branches(B.high(7n,x),B.high(14n,x),a,b,c) : S.Value}:
  %F.small(7n,x) : {paths(x,a,b,c) ==
    S.choose(S.bit(_),a,S.choose(S.bit(Nat.is_eq(B.high(14n,x),0n)),b,c)) : S.Value}
  %F.below(14n,x) : {paths(x,a,b,c) ==
    S.choose(S.bit(Nat.is_lt(x,128n)),a,S.choose(S.bit(_),b,c)) : S.Value}
  {==}

def choose(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +lo: Nat, +hi: Nat, +q: Nat, +r: Nat,
    +tail: List<&2,Nat>, a: S.Value, b: S.Value, c: S.Value,
    first: {q == 0n : Nat} -> {a == S.Good{S.Buffer{xs,S.concat(ys,[lo])}} : S.Value},
    second: {r == 0n : Nat} -> {b == S.Good{S.Buffer{xs,S.concat(ys,[128n+lo,hi])}} : S.Value},
    rest: {c == S.Good{S.Buffer{xs,S.concat(ys,D.emit(lo,q,D.emit(hi,r,tail)))}} : S.Value}) ->
  {branches(q,r,a,b,c) == S.Good{S.Buffer{xs,S.concat(ys,D.emit(lo,q,D.emit(hi,r,tail)))}} : S.Value}:
  match q r:
    case 0n _:
      first({==})
    case 1n+y 0n:
      second({==})
    case 1n+y 1n+z:
      rest

def dispatch(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat, +a: S.Value, +b: S.Value, +c: S.Value,
    first: {B.high(7n,x) == 0n : Nat} -> {a == S.Good{S.Buffer{xs,S.concat(ys,[B.low(7n,x)])}} : S.Value},
    second: {B.high(14n,x) == 0n : Nat} ->
      {b == S.Good{S.Buffer{xs,S.concat(ys,[128n+B.low(7n,x),B.low(7n,B.high(7n,x))])}} : S.Value},
    rest: {c == S.Good{S.Buffer{xs,S.concat(ys,D.encode(10n,x))}} : S.Value}) ->
  {paths(x,a,b,c) == S.Good{S.Buffer{xs,S.concat(ys,D.encode(10n,x))}} : S.Value}:
  +q = B.high(7n,x)
  +r = B.high(14n,x)
  %Equal.sym(S.Value,paths(x,a,b,c),branches(q,r,a,b,c),split(x,a,b,c)) :
    {_ == S.Good{S.Buffer{xs,S.concat(ys,D.encode(10n,x))}} : S.Value}
  choose(xs,ys,B.low(7n,x),B.low(7n,q),q,r,D.encode(8n,r),a,b,c,first,second,rest)

def one(out: S.Value, x: Nat) -> S.Value:
  S.apply(~S.push,out,S.checked_narrow(S.Word{8n},S.Word{x}))

def array(+out: S.Value, +a: S.Value, +b: S.Value) -> S.Value:
  S.seq(out,S.seq(a,S.seq(b,S.bind(S.apply(~S.push,S.apply(~S.push,S.buffer(Nil{}),a),b),
    +arg => S.bind(S.apply(~S.splice,out,arg),+end => end)))))

def marked(+x: Nat) -> S.Value:
  S.checked_narrow(S.Word{8n},S.Word{F.combine(64n,B.masked(64n,x,127n),128n)})

def other(x: Nat) -> S.Value:
  S.checked_narrow(S.Word{8n},S.Word{S.signed_shift(x,7n)})

def two(out: S.Value, +x: Nat) -> S.Value:
  array(out,marked(x),other(x))

def first(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat, stop: {B.high(7n,x) == 0n : Nat}) ->
  {one(S.Good{S.Buffer{xs,ys}},x) == S.Good{S.Buffer{xs,S.concat(ys,[B.low(7n,x)])}} : S.Value}:
  +out : S.Value = S.Good{S.Buffer{xs,ys}}
  %last(ys,B.low(7n,x)) : {one(out,x) == S.Good{S.Buffer{xs,_}} : S.Value}
  %F.final_cast(x,stop) : {one(out,x) == S.apply(~S.push,out,_) : S.Value}
  {==}

def upper(+x: Nat, stop: {B.high(14n,x) == 0n : Nat} & {B.high(14n,x) == 0n : Nat}) ->
  {other(x) == S.word(B.low(7n,B.high(7n,x))) : S.Value}:
  (p,q) = stop
  %Equal.sym(Nat,S.signed_shift(x,7n),B.high(7n,x),F.shifted(x,p)) :
    {S.checked_narrow(S.Word{8n},S.Word{_}) == S.word(B.low(7n,B.high(7n,x))) : S.Value}
  F.final_cast(B.high(7n,x),q)

def second(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat, stop: {B.high(14n,x) == 0n : Nat}) ->
  {two(S.Good{S.Buffer{xs,ys}},x) ==
    S.Good{S.Buffer{xs,S.concat(ys,[128n+B.low(7n,x),B.low(7n,B.high(7n,x))])}} : S.Value}:
  +out : S.Value = S.Good{S.Buffer{xs,ys}}
  %F.continuation(x) : {two(out,x) == array(out,_,S.word(B.low(7n,B.high(7n,x)))) : S.Value}
  %upper(x,R.duplicate(Nat,B.high(14n,x),0n,stop)) : {two(out,x) == array(out,marked(x),_) : S.Value}
  {==}

# The same procedure can start at any point in an append sequence.
def number(+out: S.Value, x: Nat) -> S.Value:
  +v = B.low(64n,x)
  S.seq(out,paths(v,one(out,v),two(out,v),run(10n,out,S.word(v))))

def integer(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat) ->
  {number(S.Good{S.Buffer{xs,ys}},x) ==
    S.Good{S.Buffer{xs,S.concat(ys,D.encode(10n,B.low(64n,x)))}} : S.Value}:
  +v = B.low(64n,x)
  +out : S.Value = S.Good{S.Buffer{xs,ys}}
  dispatch(xs,ys,v,one(out,v),two(out,v),run(10n,out,S.word(v)),
    p => first(xs,ys,v,p), p => second(xs,ys,v,p), loop(10n,xs,ys,v,D.word(x)))

def writer(xs: List<&2,Nat>, x: Nat) -> S.Value:
  number(S.buffer(xs),x)

law correct:
  for +xs: List<&2,Nat>
  for +x: Nat
  {writer(xs,x) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}

def correct(xs,x):
  integer(xs,Nil{},x)
