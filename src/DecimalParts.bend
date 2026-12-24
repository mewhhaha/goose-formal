import Base
import ./Arithmetic.bend as A
import ./Bits.bend as B
import ./Decimal.bend as N
import ./DecimalSigned.bend as D
import ./Fields.bend as F
import ./Parts.bend as P
import ./Semantics.bend as S

# Functions of the C backend append fixed text and signed numbers in
# turn. The last append is the result, so it has its own constructors.
type Parts is Data:
  PlainBytes{bytes: List<&2,Nat>, next: Parts}
  PlainNumber{value: Nat, next: Parts}
  # A name is its text and a number, appended by one call.
  PlainName{bytes: List<&2,Nat>, value: Nat, next: Parts}
  # These bytes and this number appear only when the flag is set.
  PlainOption{on: Bool, bytes: List<&2,Nat>, value: Nat, next: Parts}
  # One of two texts, chosen by the flag.
  PlainEither{on: Bool, yes: List<&2,Nat>, no: List<&2,Nat>, next: Parts}
  # A name that a function of its own appends.
  PlainCalled{bytes: List<&2,Nat>, value: Nat, next: Parts}
  ClosingBytes{bytes: List<&2,Nat>}
  # An inline writer keeps its last call apart from its own result.
  ClosingCall{bytes: List<&2,Nat>}
  ClosingNumber{value: Nat}

def copied(out: S.Value) -> S.Value:
  S.bind(out,+v => v)

# These are the unfolded calls of cc_text and cc_number.
def put(+out: S.Value,+bytes: List<&2,Nat>) -> S.Value:
  S.seq(out,S.seq(S.view(bytes),copied(S.apply(~S.splice,out,S.view(bytes)))))

def labelled(+out: S.Value,+bytes: List<&2,Nat>,+x: Nat) -> S.Value:
  S.chain(put(out,bytes),+v => D.number(v,x))

# The unfolded call of cc_id.
def name(+out: S.Value,+bytes: List<&2,Nat>,+x: Nat) -> S.Value:
  S.seq(out,S.seq(S.view(bytes),S.seq(S.word(x),S.chain(put(out,bytes),+v => S.chain(D.number(v,x),+w => w)))))

# The unfolded call of cc_type.
def renamed(+out: S.Value,+bytes: List<&2,Nat>,+x: Nat) -> S.Value:
  S.seq(out,S.seq(S.word(x),S.chain(name(out,bytes,x),+w => w)))

def last(+out: S.Value,+bytes: List<&2,Nat>) -> S.Value:
  S.chain(put(out,bytes),+w => w)

def either(+on: Bool,+out: S.Value,+yes: List<&2,Nat>,+no: List<&2,Nat>) -> S.Value:
  S.choose(S.bit(on),last(out,yes),last(out,no))

def run(parts: Parts,+out: S.Value) -> S.Value:
  match parts:
    case PlainBytes{+bytes,+next}: S.chain(put(out,bytes),+v => run(next,v))
    case PlainNumber{+x,+next}: S.chain(D.number(out,x),+v => run(next,v))
    case PlainName{+bytes,+x,+next}: S.chain(name(out,bytes,x),+v => run(next,v))
    case PlainOption{+on,+bytes,+x,+next}: S.bind(S.choose(S.bit(on),labelled(out,bytes,x),out),+v => run(next,v))
    case PlainEither{+on,+yes,+no,+next}: S.bind(either(on,out,yes,no),+v => run(next,v))
    case PlainCalled{+bytes,+x,+next}: S.chain(renamed(out,bytes,x),+v => run(next,v))
    case ClosingBytes{+bytes}: put(out,bytes)
    case ClosingCall{+bytes}: S.chain(put(out,bytes),+w => w)
    case ClosingNumber{+x}: D.number(out,x)

def option(on: Bool,bytes: List<&2,Nat>,x: Nat) -> List<&2,Nat>:
  match on:
    case True{}: S.concat(bytes,S.signed_digits(x))
    case False{}: Nil{}

def text(parts: Parts) -> List<&2,Nat>:
  match parts:
    case PlainBytes{bytes,next}: S.concat(bytes,text(next))
    case PlainNumber{x,next}: S.concat(S.signed_digits(x),text(next))
    case PlainName{bytes,x,next}: S.concat(bytes,S.concat(S.signed_digits(x),text(next)))
    case PlainOption{on,bytes,x,next}: S.concat(option(on,bytes,x),text(next))
    case PlainEither{on,yes,no,next}: S.concat(Bool.pick(List<&2,Nat>,on,yes,no),text(next))
    case PlainCalled{bytes,x,next}: S.concat(bytes,S.concat(S.signed_digits(x),text(next)))
    case ClosingBytes{bytes}: bytes
    case ClosingCall{bytes}: bytes
    case ClosingNumber{x}: S.signed_digits(x)

# Every number is its own 64-bit pattern.
def Fits(parts: Parts) -> Type:
  match parts:
    case PlainBytes{bytes,next}: Fits(next)
    case PlainNumber{x,next}: {B.low(64n,x) == x : Nat} & Fits(next)
    case PlainName{bytes,x,next}: {B.low(64n,x) == x : Nat} & Fits(next)
    case PlainOption{on,bytes,x,next}: {B.low(64n,x) == x : Nat} & Fits(next)
    case PlainEither{on,yes,no,next}: Fits(next)
    case PlainCalled{bytes,x,next}: {B.low(64n,x) == x : Nat} & Fits(next)
    case ClosingBytes{bytes}: Unit
    case ClosingCall{bytes}: Unit
    case ClosingNumber{x}: {B.low(64n,x) == x : Nat}

def result(xs: List<&2,Nat>,ys: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{xs,ys}}

def within(+ok: Bool,+a: S.Atom,yes: {True{} == ok : Bool}) -> {copied(S.within(ok,S.Good{a})) == S.Good{a} : S.Value}:
  %yes : {copied(S.within(_,S.Good{a})) == S.Good{a} : S.Value}
  {==}

def placed(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>) ->
  {put(result(xs,ys),bytes) == result(xs,S.concat(ys,bytes)) : S.Value}:
  within(Nat.is_eq(S.count(bytes),S.count(bytes)),S.Buffer{xs,S.concat(ys,bytes)},P.valid(S.count(bytes)))

# Continue after one append, and join the two pieces of text.
def step(+first: S.Value,+next: Parts,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+zs: List<&2,Nat>,
         done: {first == result(xs,S.concat(ys,zs)) : S.Value},
         rest: {run(next,result(xs,S.concat(ys,zs))) == result(xs,S.concat(S.concat(ys,zs),text(next))) : S.Value}) ->
  {S.chain(first,+v => run(next,v)) == result(xs,S.concat(ys,S.concat(zs,text(next)))) : S.Value}:
  %Equal.sym(S.Value,first,result(xs,S.concat(ys,zs)),done) :
    {S.chain(_,+v => run(next,v)) == result(xs,S.concat(ys,S.concat(zs,text(next)))) : S.Value}
  %P.assoc(ys,zs,text(next)) :
    {run(next,result(xs,S.concat(ys,zs))) == result(xs,_) : S.Value}
  rest

def integer(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: Nat,fit: {B.low(64n,x) == x : Nat}) ->
  {D.number(result(xs,ys),x) == result(xs,S.concat(ys,S.signed_digits(x))) : S.Value}:
  %fit : {D.number(result(xs,ys),_) == result(xs,S.concat(ys,S.signed_digits(_))) : S.Value}
  D.integer(xs,ys,B.low(64n,x),B.low_fits(64n,x))

def through(+first: S.Value,+goal: S.Atom,done: {first == S.Good{goal} : S.Value}) ->
  {S.chain(first,+w => w) == S.Good{goal} : S.Value}:
  %Equal.sym(S.Value,first,S.Good{goal},done) : {S.chain(_,+w => w) == S.Good{goal} : S.Value}
  {==}

def numbered(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+x: Nat,fit: {B.low(64n,x) == x : Nat}) ->
  {labelled(result(xs,ys),bytes,x) == result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(x)))) : S.Value}:
  %Equal.sym(S.Value,put(result(xs,ys),bytes),result(xs,S.concat(ys,bytes)),placed(xs,ys,bytes)) :
    {S.chain(_,+v => D.number(v,x)) == result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(x)))) : S.Value}
  %P.assoc(ys,bytes,S.signed_digits(x)) : {D.number(result(xs,S.concat(ys,bytes)),x) == result(xs,_) : S.Value}
  integer(xs,S.concat(ys,bytes),x,fit)

def named(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+x: Nat,fit: {B.low(64n,x) == x : Nat}) ->
  {name(result(xs,ys),bytes,x) == result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(x)))) : S.Value}:
  %Equal.sym(S.Value,put(result(xs,ys),bytes),result(xs,S.concat(ys,bytes)),placed(xs,ys,bytes)) :
    {S.chain(_,+v => S.chain(D.number(v,x),+w => w)) == result(xs,S.concat(ys,S.concat(bytes,S.signed_digits(x)))) : S.Value}
  through(D.number(result(xs,S.concat(ys,bytes)),x),S.Buffer{xs,S.concat(ys,S.concat(bytes,S.signed_digits(x)))},
    %P.assoc(ys,bytes,S.signed_digits(x)) : {D.number(result(xs,S.concat(ys,bytes)),x) == result(xs,_) : S.Value}
    integer(xs,S.concat(ys,bytes),x,fit))

def chosen(+on: Bool,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>,+x: Nat,fit: {B.low(64n,x) == x : Nat}) ->
  {S.choose(S.bit(on),labelled(result(xs,ys),bytes,x),result(xs,ys)) == result(xs,S.concat(ys,option(on,bytes,x))) : S.Value}:
  match on:
    case True{}: numbered(xs,ys,bytes,x,fit)
    case False{}:
      %Equal.sym(List<&2,Nat>,S.concat(ys,Nil{}),ys,F.empty(ys)) : {result(xs,ys) == result(xs,_) : S.Value}
      {==}

def closed(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>) ->
  {last(result(xs,ys),bytes) == result(xs,S.concat(ys,bytes)) : S.Value}:
  through(put(result(xs,ys),bytes),S.Buffer{xs,S.concat(ys,bytes)},placed(xs,ys,bytes))

def picked(+on: Bool,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+yes: List<&2,Nat>,+no: List<&2,Nat>) ->
  {either(on,result(xs,ys),yes,no) == result(xs,S.concat(ys,Bool.pick(List<&2,Nat>,on,yes,no))) : S.Value}:
  match on:
    case True{}: closed(xs,ys,yes)
    case False{}: closed(xs,ys,no)

# The width stays a variable, so 2^64 is never written out.
def masked(+k: Nat,+x: Nat) -> {B.low(k,B.low(k,x)) == B.low(k,x) : Nat}:
  N.low(k,B.low(k,x),B.low_fits(k,x))

def reduced(+k: Nat,+a: Nat,+b: Nat) ->
  {B.low(k,S.difference(k,B.low(k,a),b)) == S.difference(k,B.low(k,a),b) : Nat}:
  N.low(k,S.difference(k,B.low(k,a),b),A.subtract_fits(k,B.low(k,a),b,B.low_fits(k,a)))

# A condition is no call, so the source binds its result differently.
def bound(+first: S.Value,+next: Parts,+goal: S.Value,done: {S.chain(first,+v => run(next,v)) == goal : S.Value}) ->
  {S.bind(first,+v => run(next,v)) == goal : S.Value}:
  match first:
    case S.Fault{}: done
    case S.Good{+a}: done

# Every byte is appended in order, and the old buffer is unchanged.
law appended:
  for +parts: Parts
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for fit: Fits(parts)
  {run(parts,result(xs,ys)) == result(xs,S.concat(ys,text(parts))) : S.Value}

def appended(parts,xs,ys,fit):
  match parts fit:
    case PlainBytes{+bytes,+next} fit:
      step(put(result(xs,ys),bytes),next,xs,ys,bytes,placed(xs,ys,bytes),appended(next,xs,S.concat(ys,bytes),fit))
    case PlainNumber{+x,+next} fit:
      (one,later) = fit
      step(D.number(result(xs,ys),x),next,xs,ys,S.signed_digits(x),integer(xs,ys,x,one),
        appended(next,xs,S.concat(ys,S.signed_digits(x)),later))
    case PlainName{+bytes,+x,+next} fit:
      (one,later) = fit
      +word = S.signed_digits(x)
      %P.assoc(bytes,word,text(next)) :
        {run(PlainName{bytes,x,next},result(xs,ys)) == result(xs,S.concat(ys,_)) : S.Value}
      step(name(result(xs,ys),bytes,x),next,xs,ys,S.concat(bytes,word),named(xs,ys,bytes,x,one),
        appended(next,xs,S.concat(ys,S.concat(bytes,word)),later))
    case PlainOption{+on,+bytes,+x,+next} fit:
      (one,later) = fit
      +first = S.choose(S.bit(on),labelled(result(xs,ys),bytes,x),result(xs,ys))
      +added = option(on,bytes,x)
      bound(first,next,result(xs,S.concat(ys,S.concat(added,text(next)))),
        step(first,next,xs,ys,added,chosen(on,xs,ys,bytes,x,one),appended(next,xs,S.concat(ys,added),later)))
    case PlainEither{+on,+yes,+no,+next} fit:
      +first = either(on,result(xs,ys),yes,no)
      +added = Bool.pick(List<&2,Nat>,on,yes,no)
      bound(first,next,result(xs,S.concat(ys,S.concat(added,text(next)))),
        step(first,next,xs,ys,added,picked(on,xs,ys,yes,no),appended(next,xs,S.concat(ys,added),fit)))
    case PlainCalled{+bytes,+x,+next} fit:
      (one,later) = fit
      +word = S.signed_digits(x)
      %P.assoc(bytes,word,text(next)) :
        {run(PlainCalled{bytes,x,next},result(xs,ys)) == result(xs,S.concat(ys,_)) : S.Value}
      step(renamed(result(xs,ys),bytes,x),next,xs,ys,S.concat(bytes,word),
        through(name(result(xs,ys),bytes,x),S.Buffer{xs,S.concat(ys,S.concat(bytes,word))},named(xs,ys,bytes,x,one)),
        appended(next,xs,S.concat(ys,S.concat(bytes,word)),later))
    case ClosingBytes{+bytes} fit: placed(xs,ys,bytes)
    case ClosingCall{+bytes} fit: through(put(result(xs,ys),bytes),S.Buffer{xs,S.concat(ys,bytes)},placed(xs,ys,bytes))
    case ClosingNumber{+x} fit: integer(xs,ys,x,fit)
