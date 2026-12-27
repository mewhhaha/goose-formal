import Base
import ./Binding.bend as I
import ./Bits.bend as B
import ./Complement.bend as C
import ./Decimal.bend as N
import ./DecimalCapacity.bend as K
import ./DecimalCall.bend as Loop
import ./DecimalMagnitude.bend as Mag
import ./DecimalMinus.bend as M
import ./DecimalSite.bend as H
import ./DecimalSigned.bend as Source
import ./DecimalWrite.bend as D
import ./Grid.bend as G
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# The two quick tests are separate blocks, so each guard is repeated.
def guarded(+z: Bool,+t: Cmp,+h: Cmp,+one: S.Value,+two: S.Value,+slow: S.Value,+minus: S.Value,+plain: S.Value) -> S.Value:
  +last = S.choose(S.bit(z),minus,plain)
  +third = S.choose(S.bit(Cmp.is_lt(h)),last,slow)
  +second = S.choose(S.bit(Cmp.is_lt(t)),third,S.choose(S.bit(Cmp.is_ge(h)),third,two))
  S.choose(S.bit(z),second,S.choose(S.bit(Cmp.is_ge(t)),second,one))

def pair(+x: Nat) -> List<&2,Nat>:
  [H.ascii(Nat.div(x,10n)),H.ascii(Nat.mod(x,10n))]

# A word that is not negative never takes this path.
def second(cap: Nat,xs: List<&2,Nat>,x: Nat) -> S.Value:
  match cap:
    case 0n: S.Fault{}
    case 1n: S.Fault{}
    case 2n+_: Loop.result(xs,pair(x))

def kept(+cap: Nat,+b: Bool,ptr: Nat,xs: List<&2,Nat>,+x: Nat) -> W.Locals:
  +o = M.output(cap,ptr,xs)
  frame : W.Locals = W.SetAt{3n,W.Frame{0n},W.SetAt{3n,W.Frame{72n},W.SetAt{2n,W.Frame{0n},W.SetAt{1n,W.Wide{x},W.SetAt{0n,o,W.BaseLocals{}}}}}}
  word : W.Locals = W.SetAt{5n,W.Flag{False{}},W.SetAt{4n,W.Frame{40n},W.SetAt{11n,W.Wide{x},W.SetAt{3n,o,frame}}}}
  W.SetAt{6n,W.Frame{72n},W.SetAt{4n,W.Frame{72n},W.SetAt{5n,W.Flag{b},word}}}

def signed(+cap: Nat,+s: Bool,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat) -> S.Value:
  +z = Cmp.is_lt(Z.order(s,False{},x,0n))
  +n = Nat.add(limit,11n)
  +v = S.difference(64n,0n,x)
  guarded(z,Z.order(s,False{},x,10n),Z.order(s,False{},x,100n),
    Loop.result(xs,[H.ascii(x)]),second(cap,xs,x),
    H.section(n,Loop.ops(),Loop.space(cap),Loop.rest(),ptr,xs,x,m,limit),
    M.section(cap,n,M.ready(cap,z,ptr,xs,x,v),ptr,xs,v,m,limit),
    M.section(cap,n,kept(cap,z,ptr,xs,x),ptr,xs,x,m,limit))

def entry(+cap: Nat,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat) -> S.Value:
  signed(cap,Z.high(63n,x),limit,ptr,xs,x,m)

# Both keep the round limit abstract, so no turn of a loop runs here.
def emitted(+cap: Nat,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,has: G.Le(1n,cap)) ->
  {W.run_with(T.writer0(),Loop.params(cap,xs,x,ptr),m,limit) == entry(cap,limit,ptr,xs,B.low(64n,x),m) : S.Value}:
  match cap:
    case 0n: match has:
    case 1n: {==}
    case 2n: {==}
    case 3n+_: {==}

def single(+x: Nat,+xs: List<&2,Nat>,fit: Z.Below(x,10n),few: {Nat.is_lt(x,10n) == True{} : Bool}) ->
  {Loop.result(xs,[H.ascii(x)]) == Loop.result(xs,D.text(x)) : S.Value}:
  %Equal.sym(List<&2,Nat>,D.text(x),[Nat.add(48n,x)],Source.single(x,few)) :
    {Loop.result(xs,[H.ascii(x)]) == Loop.result(xs,_) : S.Value}
  %Equal.sym(Nat,H.ascii(x),Nat.add(48n,x),Loop.digit(x,fit)) :
    {Loop.result(xs,[_]) == Loop.result(xs,[Nat.add(48n,x)]) : S.Value}
  {==}

def written(+x: Nat,+q: Nat,+r: Nat,+xs: List<&2,Nat>,both: Z.Below(q,10n) & Z.Below(r,10n),
            eq: {D.text(x) == [Nat.add(48n,q),Nat.add(48n,r)] : List<&2,Nat>}) ->
  {Loop.result(xs,[H.ascii(q),H.ascii(r)]) == Loop.result(xs,D.text(x)) : S.Value}:
  (tens,units) = both
  %Equal.sym(List<&2,Nat>,D.text(x),[Nat.add(48n,q),Nat.add(48n,r)],eq) :
    {Loop.result(xs,[H.ascii(q),H.ascii(r)]) == Loop.result(xs,_) : S.Value}
  %Equal.sym(Nat,H.ascii(q),Nat.add(48n,q),Loop.digit(q,tens)) :
    {Loop.result(xs,[_,H.ascii(r)]) == Loop.result(xs,[Nat.add(48n,q),Nat.add(48n,r)]) : S.Value}
  %Equal.sym(Nat,H.ascii(r),Nat.add(48n,r),Loop.digit(r,units)) :
    {Loop.result(xs,[Nat.add(48n,q),_]) == Loop.result(xs,[Nat.add(48n,q),Nat.add(48n,r)]) : S.Value}
  {==}

def fits_pair(+cap: Nat,+x: Nat,+xs: List<&2,Nat>,has: G.Le(2n,cap)) ->
  {second(cap,xs,x) == Loop.result(xs,pair(x)) : S.Value}:
  match cap:
    case 0n: match has:
    case 1n: match has:
    case 2n+_: {==}

def checked(+cap: Nat,+x: Nat,+xs: List<&2,Nat>,both: Z.Below(Nat.div(x,10n),10n) & Z.Below(Nat.mod(x,10n),10n),
            same: {D.text(x) == [Nat.add(48n,Nat.div(x,10n)),Nat.add(48n,Nat.mod(x,10n))] : List<&2,Nat>} & {D.text(x) == [Nat.add(48n,Nat.div(x,10n)),Nat.add(48n,Nat.mod(x,10n))] : List<&2,Nat>},
            room: G.Le(S.count(D.text(x)),cap)) ->
  {second(cap,xs,x) == Loop.result(xs,D.text(x)) : S.Value}:
  (a,b) = same
  Equal.trans(S.Value,second(cap,xs,x),Loop.result(xs,pair(x)),Loop.result(xs,D.text(x)),
    fits_pair(cap,x,xs,%a : G.Le(S.count(_),cap) room),
    written(x,Nat.div(x,10n),Nat.mod(x,10n),xs,both,b))

def double(+cap: Nat,+x: Nat,+xs: List<&2,Nat>,fit: Z.Below(x,100n) & Z.Below(x,100n),large: {Nat.is_lt(x,10n) == False{} : Bool},
           room: G.Le(S.count(D.text(x)),cap)) ->
  {second(cap,xs,x) == Loop.result(xs,D.text(x)) : S.Value}:
  (a,b) = fit
  +q = Nat.div(x,10n)
  +r = Nat.mod(x,10n)
  checked(cap,x,xs,N.two(9n,x,a),R.duplicate(List<&2,Nat>,D.text(x),[Nat.add(48n,q),Nat.add(48n,r)],Source.pair(x,b,large)),room)

def many(+x: Nat,+xs: List<&2,Nat>,+slow: S.Value,large: {Nat.is_lt(x,10n) == False{} : Bool},
         done: {slow == Loop.result(xs,S.decimal(20n,x,[])) : S.Value}) -> {slow == Loop.result(xs,D.text(x)) : S.Value}:
  %D.same(x,large) : {slow == Loop.result(xs,_) : S.Value}
  done

# The guards of a word whose sign bit is clear.
def natural(+cap: Nat,+t: Cmp,+h: Cmp,+x: Nat,+xs: List<&2,Nat>,+slow: S.Value,+plain: S.Value,
            p: Source.At(x,10n,t),q: Source.At(x,10n,t),r: Source.At(x,100n,h),
            room: G.Le(S.count(D.text(x)),cap),done: {slow == Loop.result(xs,S.decimal(20n,x,[])) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(t)),
      S.choose(S.bit(Cmp.is_lt(t)),S.choose(S.bit(Cmp.is_lt(h)),plain,slow),
        S.choose(S.bit(Cmp.is_ge(h)),S.choose(S.bit(Cmp.is_lt(h)),plain,slow),second(cap,xs,x))),
      Loop.result(xs,[H.ascii(x)])) == Loop.result(xs,D.text(x)) : S.Value}:
  match t h:
    case LT{} _: single(x,xs,Source.fits(x,10n,p),Source.below(x,10n,LT{},q))
    case EQ{} LT{}: double(cap,x,xs,C.twice(x,100n,Source.fits(x,100n,r)),Source.below(x,10n,EQ{},p),room)
    case GT{} LT{}: double(cap,x,xs,C.twice(x,100n,Source.fits(x,100n,r)),Source.below(x,10n,GT{},p),room)
    case EQ{} EQ{}: many(x,xs,slow,Source.below(x,10n,EQ{},p),done)
    case EQ{} GT{}: many(x,xs,slow,Source.below(x,10n,EQ{},p),done)
    case GT{} EQ{}: many(x,xs,slow,Source.below(x,10n,GT{},p),done)
    case GT{} GT{}: many(x,xs,slow,Source.below(x,10n,GT{},p),done)

def least(x: Nat) -> {Cmp.is_lt(Nat.cmp(x,0n)) == False{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def positive(+cap: Nat,+z: Bool,+t: Cmp,+h: Cmp,+x: Nat,+xs: List<&2,Nat>,+slow: S.Value,+minus: S.Value,+plain: S.Value,
             clear: {z == False{} : Bool},p: Source.At(x,10n,t),q: Source.At(x,10n,t),r: Source.At(x,100n,h),
             room: G.Le(S.count(D.text(x)),cap),done: {slow == Loop.result(xs,S.decimal(20n,x,[])) : S.Value}) ->
  {guarded(z,t,h,Loop.result(xs,[H.ascii(x)]),second(cap,xs,x),slow,minus,plain) == Loop.result(xs,D.text(x)) : S.Value}:
  match z:
    case True{}:
      I.impossible({guarded(True{},t,h,Loop.result(xs,[H.ascii(x)]),second(cap,xs,x),slow,minus,plain) == Loop.result(xs,D.text(x)) : S.Value},
        clear)
    case False{}: natural(cap,t,h,x,xs,slow,plain,p,q,r,room,done)

def nonzero(a: Nat,b: Nat,fit: Z.Below(a,b)) -> {Nat.is_eq(Nat.sub(b,a),0n) == False{} : Bool}:
  match a b:
    case 0n 0n: match fit:
    case 1n+_ 0n: match fit:
    case 0n 1n+_: {==}
    case 1n+i 1n+j: nonzero(i,j,fit)

# Subtracting a word with its sign bit set from zero is never zero.
# This includes the signed minimum, which is its own magnitude.
def magnitude(+k: Nat,+x: Nat,sign: {Z.high(63n,x) == True{} : Bool},fit: Z.Below(x,Z.weight(k))) ->
  {Nat.is_eq(S.difference(k,0n,x),0n) == False{} : Bool}:
  match x:
    case 0n: I.impossible({Nat.is_eq(0n,0n) == False{} : Bool},Equal.sym(Bool,False{},True{},sign))
    case 1n++y: nonzero(1n+y,Z.weight(k),fit)

def opposite(+cap: Nat,+n: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,+limit: Nat,rounds: {21n == n : Nat},
             fit: Z.Below(x,Z.weight(64n)),room: G.Le(1n+S.count(D.text(S.difference(64n,0n,x))),cap),
             both: {Z.high(63n,x) == True{} : Bool} & {Z.high(63n,x) == True{} : Bool}) ->
  {M.section(cap,n,M.ready(cap,True{},ptr,xs,x,S.difference(64n,0n,x)),ptr,xs,S.difference(64n,0n,x),m,limit) ==
   Loop.result(xs,45n <> D.text(S.difference(64n,0n,x))) : S.Value}:
  (negative,high) = both
  M.negative(cap,n,ptr,xs,x,S.difference(64n,0n,x),m,limit,rounds,
    magnitude(64n,x,negative,fit),Mag.fits(x,high),room)

def plain_case(+cap: Nat,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,
               rounds: {21n == Nat.add(limit,11n) : Nat},fit: Z.Below(x,Z.weight(64n)),
               room: G.Le(S.count(D.text(x)),cap) & G.Le(S.count(D.text(x)),cap)) ->
  {signed(cap,False{},limit,ptr,xs,x,m) == Loop.result(xs,D.text(x)) : S.Value}:
  (quick,slow) = room
  +n = Nat.add(limit,11n)
  +z = Cmp.is_lt(Nat.cmp(x,0n))
  positive(cap,z,Nat.cmp(x,10n),Nat.cmp(x,100n),x,xs,
    H.section(n,Loop.ops(),Loop.space(cap),Loop.rest(),ptr,xs,x,m,limit),
    M.section(cap,n,M.ready(cap,z,ptr,xs,x,S.difference(64n,0n,x)),ptr,xs,S.difference(64n,0n,x),m,limit),
    M.section(cap,n,kept(cap,z,ptr,xs,x),ptr,xs,x,m,limit),
    least(x),{==},{==},{==},quick,Loop.sized(cap,n,ptr,xs,x,m,limit,rounds,fit,D.below(x,cap,slow)))

def route(+cap: Nat,+s: Bool,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,rounds: {21n == Nat.add(limit,11n) : Nat},
          sign: {Z.high(63n,x) == s : Bool},fit: Z.Below(x,Z.weight(64n)),
          room: G.Le(S.count(Bool.pick(List<&2,Nat>,s,45n <> D.text(S.difference(64n,0n,x)),D.text(x))),cap)) ->
  {signed(cap,s,limit,ptr,xs,x,m) ==
   Loop.result(xs,Bool.pick(List<&2,Nat>,s,45n <> D.text(S.difference(64n,0n,x)),D.text(x))) : S.Value}:
  match s:
    case True{}:
      opposite(cap,Nat.add(limit,11n),ptr,xs,x,m,limit,rounds,fit,room,R.duplicate(Bool,Z.high(63n,x),True{},sign))
    case False{}:
      plain_case(cap,limit,ptr,xs,x,m,rounds,fit,C.twice(S.count(D.text(x)),1n+cap,room))

def nonempty(+s: Bool,+x: Nat) -> G.Le(1n,S.count(Bool.pick(List<&2,Nat>,s,45n <> D.text(S.difference(64n,0n,x)),D.text(x)))):
  match s:
    case True{}: Unit{}
    case False{}: D.positive(x)

def shorter(+v: Nat,fit: Z.Below(v,K.power(19n,10n))) -> G.Le(S.count(D.text(v)),19n):
  match v:
    case 0n: Unit{}
    case 1n++z: D.limited(19n,1n+z,[],fit)

def enough(+s: Bool,+x: Nat,sign: {Z.high(63n,x) == s : Bool}) ->
  G.Le(S.count(Bool.pick(List<&2,Nat>,s,45n <> D.text(S.difference(64n,0n,x)),D.text(x))),20n):
  match s:
    case True{}: shorter(S.difference(64n,0n,x),Mag.fits(x,sign))
    case False{}: D.bound(x)

def bounded(+cap: Nat,+limit: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,rounds: {21n == Nat.add(limit,11n) : Nat},
            space: G.Le(S.count(S.signed_digits(B.low(64n,x))),cap) & G.Le(S.count(S.signed_digits(B.low(64n,x))),cap)) ->
  {W.run_with(T.writer0(),Loop.params(cap,xs,x,ptr),m,limit) == Loop.result(xs,S.signed_digits(B.low(64n,x))) : S.Value}:
  (one,many) = space
  +v = B.low(64n,x)
  Equal.trans(S.Value,W.run_with(T.writer0(),Loop.params(cap,xs,x,ptr),m,limit),entry(cap,limit,ptr,xs,v,m),Loop.result(xs,S.signed_digits(v)),
    emitted(cap,limit,ptr,xs,x,m,G.chain(1n,S.count(S.signed_digits(v)),cap,nonempty(Z.high(63n,v),v),one)),
    route(cap,Z.high(63n,v),limit,ptr,xs,v,m,rounds,{==},B.low_fits(64n,x),many))

def sized(+cap: Nat,+xs: List<&2,Nat>,+x: Nat,+ptr: Nat,+m: Nat,
          fit: G.Le(S.count(S.signed_digits(B.low(64n,x))),cap)) ->
  {W.run(T.writer0(),Loop.params(cap,xs,x,ptr),m) == S.Good{S.Buffer{xs,S.signed_digits(B.low(64n,x))}} : S.Value}:
  bounded(cap,10n,ptr,xs,x,m,{==},C.twice(S.count(S.signed_digits(B.low(64n,x))),1n+cap,fit))

# Keep the bound independent of the word reduction and the machine.
def length(+x: Nat) -> G.Le(S.count(S.signed_digits(x)),20n):
  enough(Z.high(63n,x),x,{==})

def reserve(+x: Nat) -> G.Le(S.count(S.signed_digits(x)),T.writer_room0()):
  G.chain(S.count(S.signed_digits(x)),20n,T.writer_room0(),length(x),Unit{})

# The body appends the signed decimal text and nothing else, at any
# address and for every i64.
law correct:
  for +xs: List<&2,Nat>
  for +x: Nat
  for +ptr: Nat
  for +m: Nat
  {W.run(T.writer0(),Loop.params(T.writer_room0(),xs,x,ptr),m) == S.Good{S.Buffer{xs,S.signed_digits(B.low(64n,x))}} : S.Value}

def correct(xs,x,ptr,m):
  +x = x
  sized(T.writer_room0(),xs,x,ptr,m,reserve(B.low(64n,x)))
