import Base
import ./Arithmetic.bend as Ar
import ./Binding.bend as I
import ./Bounds.bend as A
import ./Bits.bend as B
import ./Complement.bend as C
import ./ConstantWrap.bend as Wrap
import ./Decimal.bend as N
import ./DecimalCapacity.bend as K
import ./DecimalGuard.bend as G
import ./DecimalWrite.bend as W
import ./Division.bend as V
import ./LebWrite.bend as E
import ./Residue.bend as R
import ./Parts.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z

def buffer(xs: List<&2,Nat>,ys: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{xs,ys}}

def push(out: S.Value,byte: S.Value) -> S.Value:
  S.apply(~S.push,out,byte)

def one(out: S.Value,+x: Nat) -> S.Value:
  push(out,G.input(G.Single{},S.Exact{},True{},x))

def two(out: S.Value,+x: Nat) -> S.Value:
  S.bind(push(out,G.input(G.Tens{},S.Exact{},True{},x)),+next => push(next,G.input(G.Units{},S.Exact{},True{},x)))

def format(out: S.Value,+x: Nat) -> S.Value:
  S.bind(S.apply(~S.splice,out,S.signed_text(S.word(x))),+done => done)

def long(+out: S.Value,+x: Nat) -> S.Value:
  W.suffix(out,S.checked_signed(S.Exact{},63n,S.word(x)))

# The three source guards, tested in order.
def dispatch(+natural: Bool,+ten: Cmp,+hundred: Cmp,a: S.Value,b: S.Value,c: S.Value,d: S.Value) -> S.Value:
  S.choose(S.choose(S.bit(natural),S.bit(Cmp.is_lt(ten)),S.bit(False{})),a,
    S.choose(S.choose(S.bit(Cmp.is_ge(ten)),S.bit(Cmp.is_lt(hundred)),S.bit(False{})),b,
      S.choose(S.bit(Cmp.is_ge(hundred)),c,d)))

def number(+out: S.Value,+x: Nat) -> S.Value:
  S.seq(out,S.seq(S.word(x),dispatch(Cmp.is_ge(Z.compare(x,0n)),Z.compare(x,10n),Z.compare(x,100n),
    one(out,x),two(out,x),long(out,x),format(out,x))))

def single(+x: Nat,eq: {Nat.is_lt(x,10n) == True{} : Bool}) -> {W.text(x) == [Nat.add(48n,x)] : List<&2,Nat>}:
  match x:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n++r:
      I.impossible({W.text(10n+r) == [58n+r] : List<&2,Nat>},
        Equal.trans(Bool,True{},Nat.is_lt(r,0n),False{},Equal.sym(Bool,Nat.is_lt(r,0n),True{},eq),W.nonnegative(r)))

def leading(+q: Nat,+tail: List<&2,Nat>,eq: {Nat.is_lt(q,10n) == True{} : Bool},pos: {Nat.is_lt(0n,q) == True{} : Bool}) ->
  {S.decimal(19n,q,tail) == Nat.add(48n,q) <> tail : List<&2,Nat>}:
  match q:
    case 0n: I.impossible({S.decimal(19n,0n,tail) == 48n <> tail : List<&2,Nat>},Equal.sym(Bool,False{},True{},pos))
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n++r:
      I.impossible({S.decimal(19n,10n+r,tail) == (58n+r) <> tail : List<&2,Nat>},
        Equal.trans(Bool,True{},Nat.is_lt(r,0n),False{},Equal.sym(Bool,Nat.is_lt(r,0n),True{},eq),W.nonnegative(r)))

# A zero quotient would leave the word below ten.
def positive(+x: Nat,+q: Nat,+r: Nat,split: {x == V.total(9n,q,r) : Nat} & Z.Below(r,10n),
             large: {Nat.is_lt(x,10n) == False{} : Bool}) -> {Nat.is_lt(0n,q) == True{} : Bool}:
  match q:
    case 0n:
      (eq,fit) = split
      I.impossible({False{} == True{} : Bool},
        Equal.trans(Bool,True{},Nat.is_lt(r,10n),False{},Equal.sym(Bool,Nat.is_lt(r,10n),True{},R.smaller(r,10n,fit)),
          %W.zero_suffix(r) : {Nat.is_lt(_,10n) == False{} : Bool}
          %eq : {Nat.is_lt(_,10n) == False{} : Bool}
          large))
    case 1n+i: {==}

def lower(+q: Nat,+r: Nat,fit: Z.Below(q,10n) & Z.Below(r,10n)) -> {Nat.is_lt(q,10n) == True{} : Bool}:
  (a,b) = fit
  R.smaller(q,10n,a)

def pair(+x: Nat,small: Z.Below(x,100n),large: {Nat.is_lt(x,10n) == False{} : Bool}) ->
  {W.text(x) == [Nat.add(48n,Nat.div(x,10n)),Nat.add(48n,Nat.mod(x,10n))] : List<&2,Nat>}:
  match x:
    case 0n:
      I.impossible({W.text(0n) == [48n,48n] : List<&2,Nat>},large)
    case 1n++y:
      leading(Nat.div(1n+y,10n),[Nat.add(48n,Nat.mod(1n+y,10n))],
        lower(Nat.div(1n+y,10n),Nat.mod(1n+y,10n),N.two(9n,1n+y,small)),
        positive(1n+y,Nat.div(1n+y,10n),Nat.mod(1n+y,10n),V.magnitude(1n+y,9n),large))

def value(+a: S.Value,+b: S.Value,+n: Nat,both: N.Joint(a,b,n)) -> {a == S.word(n) : S.Value}:
  (x,y) = both
  x

def Clear(+x: Nat) -> Type:
  {Z.high(63n,x) == False{} : Bool}

def Plain(out: S.Value,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>) -> Type:
  {out == S.Good{S.Buffer{xs,S.concat(ys,W.text(x))}} : S.Value}

def first(+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,
          small: Z.Below(x,10n) & Z.Below(x,10n),a: Clear(x),b: Clear(x),eq: {Nat.is_lt(x,10n) == True{} : Bool}) ->
  Plain(one(buffer(xs,ys),x),x,xs,ys):
  +n = Nat.add(48n,x)
  %Equal.sym(List<&2,Nat>,W.text(x),[n],single(x,eq)) :
    {one(buffer(xs,ys),x) == S.Good{S.Buffer{xs,S.concat(ys,_)}} : S.Value}
  %Equal.sym(S.Value,G.input(G.Single{},S.Exact{},True{},x),S.word(n),
      value(G.input(G.Single{},S.Exact{},True{},x),G.output(G.Single{},x),n,
        G.active(G.Single{},S.Exact{},True{},x,small,a,b))) :
    {push(buffer(xs,ys),_) == S.Good{S.Buffer{xs,S.concat(ys,[n])}} : S.Value}
  W.single(n,xs,ys)

def appended(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+a: Nat,+b: Nat) ->
  {push(push(buffer(xs,ys),S.word(a)),S.word(b)) == S.Good{S.Buffer{xs,S.concat(ys,[a,b])}} : S.Value}:
  %E.more(ys,a,[b]) : {S.Good{S.Buffer{xs,S.append(S.append(ys,a),b)}} == S.Good{S.Buffer{xs,_}} : S.Value}
  W.single(b,xs,S.append(ys,a))

def second(+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,
           small: Z.Below(x,100n) & Z.Below(x,100n),more: Z.Below(x,100n) & Z.Below(x,100n),
           fit: Z.Below(x,100n),a: Clear(x),b: Clear(x),c: Clear(x),d: Clear(x),
           large: {Nat.is_lt(x,10n) == False{} : Bool}) ->
  Plain(two(buffer(xs,ys),x),x,xs,ys):
  +q = Nat.add(48n,Nat.div(x,10n))
  +r = Nat.add(48n,Nat.mod(x,10n))
  %Equal.sym(List<&2,Nat>,W.text(x),[q,r],pair(x,fit,large)) :
    {two(buffer(xs,ys),x) == S.Good{S.Buffer{xs,S.concat(ys,_)}} : S.Value}
  +units = G.input(G.Units{},S.Exact{},True{},x)
  %Equal.sym(S.Value,G.input(G.Tens{},S.Exact{},True{},x),S.word(q),
      value(G.input(G.Tens{},S.Exact{},True{},x),G.output(G.Tens{},x),q,
        G.active(G.Tens{},S.Exact{},True{},x,small,a,b))) :
    {S.bind(push(buffer(xs,ys),_),+next => push(next,units)) == S.Good{S.Buffer{xs,S.concat(ys,[q,r])}} : S.Value}
  %Equal.sym(S.Value,units,S.word(r),
      value(units,G.output(G.Units{},x),r,G.active(G.Units{},S.Exact{},True{},x,more,c,d))) :
    {push(push(buffer(xs,ys),S.word(q)),_) == S.Good{S.Buffer{xs,S.concat(ys,[q,r])}} : S.Value}
  appended(xs,ys,q,r)

def third(+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,fit: Z.Below(x,Z.weight(64n)),clear: Clear(x),
          large: {Nat.is_lt(x,10n) == False{} : Bool}) -> Plain(long(buffer(xs,ys),x),x,xs,ys):
  %W.same(x,large) : {long(buffer(xs,ys),x) == S.Good{S.Buffer{xs,S.concat(ys,_)}} : S.Value}
  %Equal.sym(Bool,Z.high(63n,x),False{},clear) :
    {W.suffix(buffer(xs,ys),S.within(Bool.not(_),S.word(x))) == S.Good{S.Buffer{xs,S.concat(ys,S.decimal(20n,x,[]))}} : S.Value}
  W.long(x,xs,ys,fit)

def below(+x: Nat,+n: Nat,+c: Cmp,eq: {Nat.cmp(x,n) == c : Cmp}) -> {Nat.is_lt(x,n) == Cmp.is_lt(c) : Bool}:
  %eq : {Nat.is_lt(x,n) == Cmp.is_lt(_) : Bool}
  {==}

def fits(+x: Nat,+n: Nat,eq: {Nat.cmp(x,n) == LT{} : Cmp}) -> Z.Below(x,n):
  R.below(x,n,%Equal.sym(Cmp,Nat.cmp(x,n),LT{},eq) : A.Truth(Cmp.is_lt(_)) Unit{})

def Arm(+natural: Bool,+ten: Cmp,+hundred: Cmp,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+bytes: List<&2,Nat>) -> Type:
  {dispatch(natural,ten,hundred,one(buffer(xs,ys),x),two(buffer(xs,ys),x),long(buffer(xs,ys),x),format(buffer(xs,ys),x)) ==
   S.Good{S.Buffer{xs,S.concat(ys,bytes)}} : S.Value}

def At(+x: Nat,+n: Nat,+c: Cmp) -> Type:
  {Nat.cmp(x,n) == c : Cmp}

def nonnegative(+ten: Cmp,+hundred: Cmp,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,fit: Z.Below(x,Z.weight(64n)),
                a: Clear(x),b: Clear(x),c: Clear(x),d: Clear(x),
                p: At(x,10n,ten),q: At(x,10n,ten),r: At(x,10n,ten),
                u: At(x,100n,hundred),v: At(x,100n,hundred),w: At(x,100n,hundred)) ->
  Arm(True{},ten,hundred,x,xs,ys,W.text(x)):
  match ten hundred:
    case LT{} _:
      first(x,xs,ys,C.twice(x,10n,fits(x,10n,p)),a,b,below(x,10n,LT{},q))
    case EQ{} LT{}:
      second(x,xs,ys,C.twice(x,100n,fits(x,100n,u)),C.twice(x,100n,fits(x,100n,v)),fits(x,100n,w),a,b,c,d,below(x,10n,EQ{},p))
    case GT{} LT{}:
      second(x,xs,ys,C.twice(x,100n,fits(x,100n,u)),C.twice(x,100n,fits(x,100n,v)),fits(x,100n,w),a,b,c,d,below(x,10n,GT{},p))
    case EQ{} EQ{}: third(x,xs,ys,fit,a,below(x,10n,EQ{},p))
    case EQ{} GT{}: third(x,xs,ys,fit,a,below(x,10n,EQ{},p))
    case GT{} EQ{}: third(x,xs,ys,fit,a,below(x,10n,GT{},p))
    case GT{} GT{}: third(x,xs,ys,fit,a,below(x,10n,GT{},p))

def natural(x: Nat) -> {Cmp.is_ge(Nat.cmp(x,0n)) == True{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def Route(+s: Bool,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>) -> Type:
  Arm(Cmp.is_ge(Z.order(s,False{},x,0n)),Z.order(s,False{},x,10n),Z.order(s,False{},x,100n),x,xs,ys,S.signed_digits(x))

# A negative word fails every guard, including at the signed minimum.
def route(+s: Bool,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,fit: Z.Below(x,Z.weight(64n)),
          a: {Z.high(63n,x) == s : Bool},b: {Z.high(63n,x) == s : Bool},c: {Z.high(63n,x) == s : Bool},
          d: {Z.high(63n,x) == s : Bool},e: {Z.high(63n,x) == s : Bool}) -> Route(s,x,xs,ys):
  match s:
    case True{}: {==}
    case False{}:
      +ten = Nat.cmp(x,10n)
      +hundred = Nat.cmp(x,100n)
      %Equal.sym(Bool,Z.high(63n,x),False{},e) :
        Arm(Cmp.is_ge(Nat.cmp(x,0n)),ten,hundred,x,xs,ys,
          Bool.pick(List<&2,Nat>,_,45n <> W.text(S.difference(64n,0n,x)),W.text(x)))
      %Equal.sym(Bool,Cmp.is_ge(Nat.cmp(x,0n)),True{},natural(x)) : Arm(_,ten,hundred,x,xs,ys,W.text(x))
      nonnegative(ten,hundred,x,xs,ys,fit,a,b,c,d,{==},{==},{==},{==},{==},{==})

# The exact bytes for every i64 pattern, after any earlier output.
law integer:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +x: Nat
  for fit: Z.Below(x,Z.weight(64n))
  {number(S.Good{S.Buffer{xs,ys}},x) == S.Good{S.Buffer{xs,S.concat(ys,S.signed_digits(x))}} : S.Value}

def integer(xs,ys,x,fit):
  route(Z.high(63n,x),x,xs,ys,fit,{==},{==},{==},{==},{==})

# A word with its sign bit set is written as a minus sign and the digits
# of its magnitude, 0 - v modulo 2^k. Any other word is written as it
# stands. Keep the width k a parameter. Its weight would otherwise
# expand in unary.
def Reads(+k: Nat,s: Bool,+v: Nat,bytes: List<&2,Nat>) -> Type:
  match s bytes:
    case False{} +ds: W.Canonical(20n,v,v,ds)
    case True{} Nil{}: Empty
    case True{} +b <> +ds: {b == 45n : Nat} & W.Canonical(20n,S.difference(k,0n,v),S.difference(k,0n,v),ds)

def strict(+k: Nat,+y: Nat) -> Z.Below(Nat.sub(Z.weight(k),1n+y),Z.weight(k)):
  %Equal.sym(Nat,Z.weight(k),1n+Z.mask(k),Wrap.successor(k)) : Z.Below(Nat.sub(_,1n+y),_)
  Ar.remainder(Z.mask(k),y)

def Each(+k: Nat) -> Type:
  @+m: Nat -> Z.Below(m,Z.weight(k)) -> W.Canonical(20n,m,m,W.text(m))

def written(+k: Nat,+s: Bool,+v: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,s,45n <> W.text(S.difference(k,0n,v)),W.text(v))

def reads(+k: Nat,+s: Bool,+v: Nat,sign: {Z.high(63n,v) == s : Bool},fit: Z.Below(v,Z.weight(k)),all: Each(k)) ->
  Reads(k,s,v,written(k,s,v)):
  match s v:
    case False{} _: all(v,fit)
    case True{} 0n: I.impossible(Reads(k,True{},0n,written(k,True{},0n)),Equal.sym(Bool,False{},True{},sign))
    case True{} 1n++y: ({==},all(Nat.sub(Z.weight(k),1n+y),strict(k,y)))

def one_width(+k: Nat,width: {k == 64n : Nat},+m: Nat,fit: Z.Below(m,Z.weight(k))) -> W.Canonical(20n,m,m,W.text(m)):
  W.spelled(19n,m,K.bridge(5n,k,20n,m,fit,%Equal.sym(Nat,k,64n,width) : {65n == 1n+_ : Nat} {==},{==}))

def each(+k: Nat,width: {k == 64n : Nat} & {k == 64n : Nat}) -> Each(k):
  (a,b) = width
  m => fit => one_width(k,b,m,fit)

def at_width(+k: Nat,+v: Nat,+s: Bool,sign: {Z.high(63n,v) == s : Bool},fit: Z.Below(v,Z.weight(k)),
             width: {k == 64n : Nat} & {k == 64n : Nat}) -> Reads(k,s,v,written(k,s,v)):
  reads(k,s,v,sign,fit,each(k,width))

law signed:
  for +v: Nat
  for fit: Z.Below(v,Z.weight(64n))
  Reads(64n,Z.high(63n,v),v,S.signed_digits(v))

def signed(v,fit):
  at_width(64n,v,Z.high(63n,v),{==},fit,({==},{==}))

# A text prefix is copied first. The number then follows it.
def after(out: S.Value,+x: Nat) -> S.Value:
  S.chain(out,+v => S.chain(number(v,x),+w => w))

def through(+y: S.Atom,+x: Nat,+goal: S.Atom,eq: {number(S.Good{y},x) == S.Good{goal} : S.Value}) ->
  {after(S.Good{y},x) == S.Good{goal} : S.Value}:
  %Equal.sym(S.Value,number(S.Good{y},x),S.Good{goal},eq) : {S.chain(_,+w => w) == S.Good{goal} : S.Value}
  {==}

def copied(+ok: Bool,+y: S.Atom,+x: Nat,+goal: S.Atom,yes: {True{} == ok : Bool},
           eq: {number(S.Good{y},x) == S.Good{goal} : S.Value}) ->
  {after(S.bind(S.within(ok,S.Good{y}),+v => v),x) == S.Good{goal} : S.Value}:
  %yes : {after(S.bind(S.within(_,S.Good{y}),+v => v),x) == S.Good{goal} : S.Value}
  through(y,x,goal,eq)

law named:
  for +xs: List<&2,Nat>
  for +prefix: List<&2,Nat>
  for +x: Nat
  for fit: Z.Below(x,Z.weight(64n))
  {after(S.bind(S.apply(~S.splice,S.buffer(xs),S.view(prefix)),+v => v),x) ==
   S.Good{S.Buffer{xs,S.concat(prefix,S.signed_digits(x))}} : S.Value}

def named(xs,prefix,x,fit):
  copied(Nat.is_eq(S.count(prefix),S.count(prefix)),S.Buffer{xs,prefix},x,
    S.Buffer{xs,S.concat(prefix,S.signed_digits(x))},P.valid(S.count(prefix)),integer(xs,prefix,x,fit))

# A labelled number is the label, one byte, the number and a last byte.
def labelled(out: S.Value,+a: Nat,+b: Nat,+x: Nat) -> S.Value:
  S.bind(out,+v =>
    S.bind(S.apply(~S.push,v,S.word(a)),+w =>
      S.bind(S.apply(~S.splice,w,S.signed_text(S.word(x))),+t =>
        S.bind(S.apply(~S.push,t,S.word(b)),+u => u))))

def label(+a: Nat,+b: Nat,+tag: List<&2,Nat>,+ds: List<&2,Nat>) ->
  {S.append(S.concat(S.append(tag,a),ds),b) == S.concat(tag,a <> S.concat(ds,[b])) : List<&2,Nat>}:
  %Equal.sym(List<&2,Nat>,S.append(tag,a),S.concat(tag,[a]),E.last(tag,a)) :
    {S.append(S.concat(_,ds),b) == S.concat(tag,a <> S.concat(ds,[b])) : List<&2,Nat>}
  %Equal.sym(List<&2,Nat>,S.concat(S.concat(tag,[a]),ds),S.concat(tag,a <> ds),P.assoc(tag,[a],ds)) :
    {S.append(_,b) == S.concat(tag,a <> S.concat(ds,[b])) : List<&2,Nat>}
  %Equal.sym(List<&2,Nat>,S.append(S.concat(tag,a <> ds),b),S.concat(S.concat(tag,a <> ds),[b]),E.last(S.concat(tag,a <> ds),b)) :
    {_ == S.concat(tag,a <> S.concat(ds,[b])) : List<&2,Nat>}
  P.assoc(tag,a <> ds,[b])

law field:
  for +xs: List<&2,Nat>
  for +tag: List<&2,Nat>
  for +a: Nat
  for +b: Nat
  for +x: Nat
  {labelled(S.apply(~S.splice,S.buffer(xs),S.view(tag)),a,b,x) ==
   S.Good{S.Buffer{xs,S.concat(tag,a <> S.concat(S.signed_digits(x),[b]))}} : S.Value}

def field(xs,tag,a,b,x):
  +ds = S.signed_digits(x)
  %P.valid(S.count(tag)) :
    {labelled(S.within(_,S.Good{S.Buffer{xs,tag}}),a,b,x) ==
     S.Good{S.Buffer{xs,S.concat(tag,a <> S.concat(ds,[b]))}} : S.Value}
  %label(a,b,tag,ds) :
    {S.Good{S.Buffer{xs,S.append(S.concat(S.append(tag,a),ds),b)}} == S.Good{S.Buffer{xs,_}} : S.Value}
  {==}
