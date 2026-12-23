import Base
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./FrameOwner.bend as O
import ./ImageMemo.bend as I
import ./Semantics.bend as S
import ./Signed.bend as Z

# Decide whether a record owns storage through its tail. Every call to
# the byte-record query and every cache word is checked, or not, as
# FrameOwner.Rule says.
def checked(k: O.Rule) -> Bool:
  match k:
    case O.Plain{_}: False{}
    case O.Checked{}: True{}

def policy(k: O.Rule) -> S.Policy:
  match k:
    case O.Plain{p}: p
    case O.Checked{}: S.Exact{}

# Cache one answer in the row of the record that was asked about.
def store(k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,v: Bool) -> S.Value:
  +k = k
  I.source(xs,ys,j,f,v,checked(k),policy(k))

def put(k: O.Rule,+xs: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,r: H.Reply) -> S.Value:
  match r:
    case H.Failed{}: S.Fault{}
    case H.Flagged{b,ys}: store(k,xs,ys,j,f,b)

# A variable array owns its storage. A limited one does when it has no
# fixed count.
def grows(+ys: List<&2,List<&2,Nat>>,+t: Nat) -> S.Value:
  +kind = T.fetch(S.table(ys),S.word(t),9n)
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(1n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(2n)),
      S.binary(S.SignedLt{},S.Exact{},T.fetch(S.table(ys),S.word(t),2n),S.word(0n))))

def enum(+ys: List<&2,List<&2,Nat>>,+t: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},T.kind(ys,t),S.word(9n)),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},T.fetch(S.table(ys),S.word(t),5n),S.power(31n)),S.word(0n)))

def array(+ys: List<&2,List<&2,Nat>>,+t: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},T.kind(ys,t),S.word(5n))

# The type of the tail field settles the answer when it is an array or
# an enum with an image. Any other type is asked in turn.
def rest(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+t: Nat,deep: S.Value) -> S.Value:
  S.choose(array(ys,t),S.choose(grows(ys,t),store(k,xs,ys,j,f,True{}),store(k,xs,ys,j,f,False{})),
    put(k,xs,j,f,O.reply(S.choose(enum(ys,t),S.Good{D.keep(xs,ys,True{})},deep))))

def prior(record: S.Atom,+known: S.Value,rest: S.Value) -> S.Value:
  S.seq(known,S.choose(S.binary(S.SignedGe{},S.Exact{},known,S.word(0n)),
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},known,S.word(1n)),S.Good{record}),rest))

def turn(k: O.Rule,r: H.Reply,+xs: List<&2,List<&2,Nat>>,+j: Nat,next: @+zs:List<&2,List<&2,Nat>> -> S.Value) -> S.Value:
  match r:
    case H.Failed{}: S.Fault{}
    case H.Flagged{b,+zs}:
      +k = k
      +t = O.tail(zs,j)
      S.choose(S.bit(b),O.no(xs,zs),S.within(Nat.is_lt(j,S.rows(zs)),S.choose(S.bit(Cmp.is_lt(Z.compare(t,0n))),O.no(xs,zs),
        prior(D.record(xs,zs),I.known(zs,j,checked(k),policy(k)),S.within(Nat.is_lt(t,S.rows(xs)),next(zs))))))

def look(n: Nat,+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+ +m:
      S.choose(T.ignore(ys,j),O.no(xs,ys),turn(k,O.reply(O.call(k,xs,ys,j,f)),xs,j,
        +zs => rest(k,xs,zs,j,f,O.after(xs,zs,j),look(m,k,xs,zs,O.after(xs,zs,j),f))))

def run(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool) -> S.Value:
  look(1n+S.rows(ys),k,xs,ys,i,f)

# Whatever the input, the outcome is a fault or a flag beside the same
# number of type rows.
def putting(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+f: Bool,+r: H.Reply,fits: H.Sized(n,r)) ->
  H.Proper(xs,n,put(k,xs,j,f,r)):
  match r:
    case H.Failed{}: H.fault(xs,n)
    case H.Flagged{b,ys}: I.proper(xs,ys,n,j,f,b,checked(k),policy(k),fits)

def resting(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+f: Bool,+t: Nat,+deep: S.Value,
            +length: {S.rows(ys) == n : Nat},below: H.Proper(xs,n,deep)) -> H.Proper(xs,n,rest(k,xs,ys,j,f,t,deep)):
  +yes = store(k,xs,ys,j,f,True{})
  +no = store(k,xs,ys,j,f,False{})
  +one : S.Value = S.Good{D.keep(xs,ys,True{})}
  +last = S.choose(enum(ys,t),one,deep)
  H.choose(xs,n,array(ys,t),S.choose(grows(ys,t),yes,no),put(k,xs,j,f,O.reply(last)),
    H.choose(xs,n,grows(ys,t),yes,no,I.proper(xs,ys,n,j,f,True{},checked(k),policy(k),length),
      I.proper(xs,ys,n,j,f,False{},checked(k),policy(k),length)),
    putting(k,xs,n,j,f,O.reply(last),O.sized(xs,n,last,H.choose(xs,n,enum(ys,t),one,deep,H.good(xs,ys,n,True{},length),below))))

def asked(+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+b: Bool,+next: S.Value,
          +fits: {S.rows(zs) == n : Nat},below: H.Proper(xs,n,next)) -> H.Proper(xs,n,turn(k,H.Flagged{b,zs},xs,j,+us => next)):
  +t = O.tail(zs,j)
  +known = I.known(zs,j,checked(k),policy(k))
  +rec : S.Value = S.Good{D.record(xs,zs)}
  +old = S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},known,S.word(1n)),rec)
  +ge = S.binary(S.SignedGe{},S.Exact{},known,S.word(0n))
  +more = S.within(Nat.is_lt(t,S.rows(xs)),next)
  +neg = S.bit(Cmp.is_lt(Z.compare(t,0n)))
  +ask = S.seq(known,S.choose(ge,old,more))
  H.choose(xs,n,S.bit(b),O.no(xs,zs),S.within(Nat.is_lt(j,S.rows(zs)),S.choose(neg,O.no(xs,zs),ask)),
    H.good(xs,zs,n,False{},fits),
    H.within(xs,n,Nat.is_lt(j,S.rows(zs)),S.choose(neg,O.no(xs,zs),ask),
      H.choose(xs,n,neg,O.no(xs,zs),ask,H.good(xs,zs,n,False{},fits),
        H.after(xs,n,known,S.choose(ge,old,more),H.choose(xs,n,ge,old,more,H.stored(xs,zs,n,known,fits),
          H.within(xs,n,Nat.is_lt(t,S.rows(xs)),next,below))))))

def turning(+k: O.Rule,+r: H.Reply,+xs: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,next: @+zs:List<&2,List<&2,Nat>> -> S.Value,
            fits: H.Sized(n,r),below: @+zs:List<&2,List<&2,Nat>> -> {S.rows(zs) == n : Nat} -> H.Proper(xs,n,next(zs))) ->
  H.Proper(xs,n,turn(k,r,xs,j,next)):
  match r:
    case H.Failed{}: H.fault(xs,n)
    case H.Flagged{+b,+zs}:
      +fits : {S.rows(zs) == n : Nat} = fits
      asked(k,xs,zs,n,j,b,next(zs),fits,below(zs,fits))

def moved(+xs: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,+v: S.Value,same: {a == b : Nat},ok: H.Proper(xs,a,v)) -> H.Proper(xs,b,v):
  %same : H.Proper(xs,_,v)
  ok

def go(m: Nat,k: O.Rule,xs: List<&2,List<&2,Nat>>,j: Nat,f: Bool,zs: List<&2,List<&2,Nat>>) -> S.Value:
  +k = k
  +xs = xs
  +zs = zs
  +j = j
  +f = f
  +t = O.after(xs,zs,j)
  rest(k,xs,zs,j,f,t,look(m,k,xs,zs,t,f))

def proper(n: Nat,+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) ->
  H.Proper(xs,S.rows(ys),look(n,k,xs,ys,j,f)):
  match n:
    case 0n: H.fault(xs,S.rows(ys))
    case 1n+ +m:
      +size = S.rows(ys)
      +c = O.call(k,xs,ys,j,f)
      H.choose(xs,size,T.ignore(ys,j),O.no(xs,ys),turn(k,O.reply(c),xs,j,+zs => go(m,k,xs,j,f,zs)),H.good(xs,ys,size,False{},{==}),
        turning(k,O.reply(c),xs,size,j,+zs => go(m,k,xs,j,f,zs),O.sized(xs,size,c,O.proper(k,xs,ys,j,f)),
          +zs => fits =>
            +fits : {S.rows(zs) == size : Nat} = fits
            +i = O.after(xs,zs,j)
            resting(k,xs,zs,size,j,f,i,look(m,k,xs,zs,i,f),fits,
              moved(xs,S.rows(zs),size,look(m,k,xs,zs,i,f),fits,proper(m,k,xs,zs,i,f)))))
