import Base
import ./DecimalAgreement.bend as A
import ./DecimalScan.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SuffixRun.bend as R
import ./SuffixScan.bend as Scan
import ./SuffixTrip.bend as X
import ./Wasm.bend as W

# The compiled bounds around the reader, against the source subslice.
def attempt(+m: Nat, +l: Scan.Letter, +e: Nat, +xs: List<&2,Nat>) -> S.Value:
  +z = S.word(0n)
  X.whole(m,l,e,D.trip(1n+S.count(xs),S.Modulo{m},R.front(e,xs),z,z,z))

def inside(+over: Bool, +held: Bool, read: S.Value) -> S.Value:
  S.choose(S.bit(over),S.Fault{},S.choose(S.bit(held),read,S.Fault{}))

def ranged(+e: Nat, +xs: List<&2,Nat>, read: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_eq(e,0n)),X.none(),
    S.choose(S.bit(Cmp.is_le(Z.compare(e,18n))),
      inside(W.greater(e,S.count(xs)),Nat.is_le(e,S.count(xs)),read),X.none()))

def flipped(c: Cmp) -> {Cmp.is_gt(c) == Bool.not(Cmp.is_le(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def greater(e: Nat, n: Nat) -> {W.greater(e,n) == Bool.not(Nat.is_le(e,n)) : Bool}:
  match e n:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i +n: flipped(Nat.cmp(1n+i,n))

def held(+m: Nat, +l: Scan.Letter, +e: Nat, +xs: List<&2,Nat>, +held: Bool, link: {Nat.is_le(e,S.count(xs)) == held : Bool}) ->
  {inside(Bool.not(held),held,attempt(m,l,e,xs)) ==
    Scan.judge(S.Modulo{m},S.word(Scan.shift(l)),Scan.number(S.Modulo{m},R.slice(held,e,xs))) : S.Value}:
  match held:
    case False{}: {==}
    case True{}:
      +z = S.word(0n)
      %R.opened(e,xs) : {attempt(m,l,e,xs) == Scan.judge(S.Modulo{m},S.word(Scan.shift(l)),Scan.number(S.Modulo{m},_)) : S.Value}
      %R.same(e,xs,m,link) :
        {attempt(m,l,e,xs) == X.whole(m,l,e,_) : S.Value}
      {==}

def guarded(zero: Bool, c: Cmp, +read: S.Value) ->
  {S.choose(S.bit(zero),X.none(),S.choose(S.bit(Cmp.is_le(c)),read,X.none())) ==
    S.choose(S.binary(S.Or{},S.Exact{},S.bit(zero),S.bit(Cmp.is_gt(c))),Scan.none(),read) : S.Value}:
  match zero c:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def agree(+m: Nat, +l: Scan.Letter, +e: Nat, +xs: List<&2,Nat>) ->
  {ranged(e,xs,attempt(m,l,e,xs)) == Scan.ranged(S.Modulo{m},S.view(xs),S.word(e),S.word(Scan.shift(l))) : S.Value}:
  +n = S.count(xs)
  +got = attempt(m,l,e,xs)
  +in = Nat.is_le(e,n)
  +goal = Scan.ranged(S.Modulo{m},S.view(xs),S.word(e),S.word(Scan.shift(l)))
  %Equal.sym(Bool,W.greater(e,n),Bool.not(in),greater(e,n)) :
    {S.choose(S.bit(Nat.is_eq(e,0n)),X.none(),S.choose(S.bit(Cmp.is_le(Z.compare(e,18n))),inside(_,in,got),X.none())) == goal : S.Value}
  %Equal.sym(S.Value,inside(Bool.not(in),in,got),Scan.judge(S.Modulo{m},S.word(Scan.shift(l)),Scan.number(S.Modulo{m},R.slice(in,e,xs))),
      held(m,l,e,xs,in,{==})) :
    {S.choose(S.bit(Nat.is_eq(e,0n)),X.none(),S.choose(S.bit(Cmp.is_le(Z.compare(e,18n))),_,X.none())) == goal : S.Value}
  guarded(Nat.is_eq(e,0n),Z.compare(e,18n),Scan.judge(S.Modulo{m},S.word(Scan.shift(l)),Scan.number(S.Modulo{m},R.slice(in,e,xs))))

# The compiled letter checks. Each letter is one of two bytes.
def unit(upper: Bool, lower: Bool, +yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(upper),yes,S.choose(S.bit(Bool.not(lower)),no,yes))

def units(+b: Nat, +kilo: S.Value, +mega: S.Value, +giga: S.Value, +tera: S.Value, +absent: S.Value) -> S.Value:
  unit(Nat.is_eq(b,75n),Nat.is_eq(b,107n),kilo,unit(Nat.is_eq(b,77n),Nat.is_eq(b,109n),mega,
    unit(Nat.is_eq(b,71n),Nat.is_eq(b,103n),giga,unit(Nat.is_eq(b,84n),Nat.is_eq(b,116n),tera,absent))))

def lettered(+e: Nat, +xs: List<&2,Nat>, +kilo: S.Value, +mega: S.Value, +giga: S.Value, +tera: S.Value, +absent: S.Value) -> S.Value:
  +at = S.difference(64n,e,1n)
  +n = S.count(xs)
  S.choose(S.bit(Nat.is_ge(at,n)),S.Fault{},S.choose(S.bit(Nat.is_lt(at,n)),
    units(W.byte(xs,at),kilo,mega,giga,tera,absent),S.Fault{}))

def trimmed(+e: Nat, rest: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ne(e,0n)),rest,X.none())

# The last byte is loaded again for the second comparison.
def dropped(sign: Cmp, +held: Bool, +upper: Bool, +lower: Bool, +cut: S.Value, +all: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_le(sign)),all,
    S.choose(S.bit(held),S.choose(S.bit(upper),cut,
      S.choose(S.bit(held),S.choose(S.bit(Bool.not(lower)),all,cut),S.Fault{})),S.Fault{}))

def started(+xs: List<&2,Nat>, +cut: S.Value, +all: S.Value) -> S.Value:
  +n = S.count(xs)
  +at = S.difference(64n,n,1n)
  dropped(Z.compare(n,0n),Nat.is_lt(at,n),Nat.is_eq(W.byte(xs,at),66n),Nat.is_eq(W.byte(xs,at),98n),cut,all)

def one(x: Bool, y: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(x),S.bit(y))

# The same choice of a letter, made before the rest instead of after it.
def picked(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +h: Bool,
           +p: S.Policy, +xs: S.Value, +end: S.Value) ->
  {unit(a,b,Scan.scaled(p,xs,end,S.word(10n)),unit(c,d,Scan.scaled(p,xs,end,S.word(20n)),
      unit(e,f,Scan.scaled(p,xs,end,S.word(30n)),unit(g,h,Scan.scaled(p,xs,end,S.word(40n)),Scan.scaled(p,xs,end,S.word(0n)))))) ==
    Scan.scaled(p,xs,end,S.choose(one(a,b),S.word(10n),S.choose(one(c,d),S.word(20n),
      S.choose(one(e,f),S.word(30n),S.choose(one(g,h),S.word(40n),S.word(0n)))))) : S.Value}:
  match a b c d e f g h:
    case True{} _ _ _ _ _ _ _: {==}
    case False{} True{} _ _ _ _ _ _: {==}
    case False{} False{} True{} _ _ _ _ _: {==}
    case False{} False{} False{} True{} _ _ _ _: {==}
    case False{} False{} False{} False{} True{} _ _ _: {==}
    case False{} False{} False{} False{} False{} True{} _ _: {==}
    case False{} False{} False{} False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{} False{} False{} False{}: {==}

def rest(+m: Nat, +e: Nat, +xs: List<&2,Nat>, +shift: Nat) -> S.Value:
  Scan.scaled(S.Modulo{m},S.view(xs),S.word(e),S.word(shift))

def letters(+m: Nat, +e: Nat, +xs: List<&2,Nat>, +b: Nat) -> S.Value:
  units(b,rest(m,e,xs,10n),rest(m,e,xs,20n),rest(m,e,xs,30n),rest(m,e,xs,40n),rest(m,e,xs,0n))

def after(+m: Nat, +e: Nat, +xs: List<&2,Nat>, x: S.Value) -> S.Value:
  +x = x
  S.seq(x,Scan.scaled(S.Modulo{m},S.view(xs),S.word(e),Scan.unit(S.Modulo{m},x)))

def loaded(+m: Nat, +e: Nat, +xs: List<&2,Nat>, +b: Nat, c: Cmp) ->
  {S.choose(S.bit(Cmp.is_ge(c)),S.Fault{},S.choose(S.bit(Cmp.is_lt(c)),letters(m,e,xs,b),S.Fault{})) ==
    after(m,e,xs,S.within(Cmp.is_lt(c),S.word(b))) : S.Value}:
  match c:
    case LT{}:
      picked(Nat.is_eq(b,75n),Nat.is_eq(b,107n),Nat.is_eq(b,77n),Nat.is_eq(b,109n),Nat.is_eq(b,71n),Nat.is_eq(b,103n),
        Nat.is_eq(b,84n),Nat.is_eq(b,116n),S.Modulo{m},S.view(xs),S.word(e))
    case EQ{}: {==}
    case GT{}: {==}

# A load repeats the bound that the index already checked.
def twice(held: Bool, +x: S.Value) -> {S.within(held,x) == S.within(held,S.within(held,x)) : S.Value}:
  match held:
    case True{}: {==}
    case False{}: {==}

def byte(+xs: List<&2,Nat>, +at: Nat) ->
  {S.within(Nat.is_lt(at,S.count(xs)),S.word(W.byte(xs,at))) == S.apply(~S.index,S.view(xs),S.word(at)) : S.Value}:
  +held = Nat.is_lt(at,S.count(xs))
  +x = S.word(W.byte(xs,at))
  %Equal.sym(S.Value,S.fetch(xs,at),S.within(held,x),A.fetched(xs,at)) : {S.within(held,x) == S.within(held,_) : S.Value}
  twice(held,x)

def empty(zero: Bool, +rest: S.Value) ->
  {S.choose(S.bit(Bool.not(zero)),rest,X.none()) == S.choose(S.bit(zero),Scan.none(),rest) : S.Value}:
  match zero:
    case True{}: {==}
    case False{}: {==}

def suffix(+m: Nat, +e: Nat, +xs: List<&2,Nat>) ->
  {trimmed(e,lettered(e,xs,rest(m,e,xs,10n),rest(m,e,xs,20n),rest(m,e,xs,30n),rest(m,e,xs,40n),rest(m,e,xs,0n))) ==
    Scan.suffix(S.Modulo{m},S.view(xs),S.word(e)) : S.Value}:
  +n = S.count(xs)
  +at = S.difference(64n,e,1n)
  +b = W.byte(xs,at)
  +got = S.choose(S.bit(Nat.is_ge(at,n)),S.Fault{},S.choose(S.bit(Nat.is_lt(at,n)),letters(m,e,xs,b),S.Fault{}))
  %byte(xs,at) : {trimmed(e,got) == S.choose(S.bit(Nat.is_eq(e,0n)),Scan.none(),after(m,e,xs,_)) : S.Value}
  %loaded(m,e,xs,b,Nat.cmp(at,n)) : {trimmed(e,got) == S.choose(S.bit(Nat.is_eq(e,0n)),Scan.none(),_) : S.Value}
  empty(Nat.is_eq(e,0n),got)

def whole(+m: Nat, +xs: List<&2,Nat>, end: S.Value) -> S.Value:
  +end = end
  S.seq(end,Scan.suffix(S.Modulo{m},S.view(xs),end))

def cut(+m: Nat, +xs: List<&2,Nat>, +sign: Cmp, +held: Bool, +x: Bool, +y: Bool, +at: Nat, +n: Nat) ->
  {dropped(sign,held,x,y,Scan.suffix(S.Modulo{m},S.view(xs),S.word(at)),Scan.suffix(S.Modulo{m},S.view(xs),S.word(n))) ==
    whole(m,xs,S.choose(S.choose(S.bit(Cmp.is_gt(sign)),S.binary(S.Or{},S.Exact{},S.within(held,S.bit(x)),S.within(held,S.bit(y))),S.bit(False{})),
      S.word(at),S.word(n))) : S.Value}:
  match sign held x y:
    case LT{} _ _ _: {==}
    case EQ{} _ _ _: {==}
    case GT{} False{} _ _: {==}
    case GT{} True{} True{} _: {==}
    case GT{} True{} False{} True{}: {==}
    case GT{} True{} False{} False{}: {==}

def compared(held: Bool, +b: Nat, +k: Nat, +m: Nat) ->
  {S.within(held,S.bit(Nat.is_eq(b,k))) == S.binary(S.Eq{},S.Modulo{m},S.within(held,S.word(b)),S.word(k)) : S.Value}:
  match held:
    case True{}: {==}
    case False{}: {==}

def size(+m: Nat, +xs: List<&2,Nat>) ->
  {started(xs,Scan.suffix(S.Modulo{m},S.view(xs),S.word(S.difference(64n,S.count(xs),1n))),
      Scan.suffix(S.Modulo{m},S.view(xs),S.word(S.count(xs)))) == Scan.size(S.Modulo{m},S.view(xs)) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +n = S.count(xs)
  +at = S.difference(64n,n,1n)
  +b = W.byte(xs,at)
  +held = Nat.is_lt(at,n)
  +sign = Z.compare(n,0n)
  +got = started(xs,Scan.suffix(p,S.view(xs),S.word(at)),Scan.suffix(p,S.view(xs),S.word(n)))
  %byte(xs,at) :
    {got == whole(m,xs,S.choose(S.choose(S.bit(Cmp.is_gt(sign)),Scan.either(p,_,66n,98n),S.bit(False{})),S.word(at),S.word(n))) : S.Value}
  %compared(held,b,66n,m) :
    {got == whole(m,xs,S.choose(S.choose(S.bit(Cmp.is_gt(sign)),
      S.binary(S.Or{},p,_,S.binary(S.Eq{},p,S.within(held,S.word(b)),S.word(98n))),S.bit(False{})),S.word(at),S.word(n))) : S.Value}
  %compared(held,b,98n,m) :
    {got == whole(m,xs,S.choose(S.choose(S.bit(Cmp.is_gt(sign)),
      S.binary(S.Or{},p,S.within(held,S.bit(Nat.is_eq(b,66n))),_),S.bit(False{})),S.word(at),S.word(n))) : S.Value}
  cut(m,xs,sign,held,Nat.is_eq(b,66n),Nat.is_eq(b,98n),at,n)
