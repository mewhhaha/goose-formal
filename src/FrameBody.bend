import Base
import ./BINDINGS.bend as BND
import ./FrameCacheSource.bend as Y
import ./FrameCalls.bend as N
import ./FrameCode.bend as F
import ./FrameRule.bend as R
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The body around the four loops, in the same steps for model and source.
# Only the model rebuilds the reply of a loop.
def again(m: F.Mode,v: S.Value) -> S.Value:
  match m:
    case F.Model{}: S.chain(v,+x => S.bind(S.second(x),+r => V.pair(S.first(x),r)))
    case F.Source{_,_,_}: v

def loop(m: F.Mode,s: S.Schedule,+g: R.Group,env: G.Env,r: S.Value,+j: S.Value,a: S.Value) -> S.Value:
  V.go(m,s,g,G.Bind{F.cursor(g),j,env},r,j,a)

def scan(+m: F.Mode,s: S.Schedule,g: R.Group,env: G.Env,r: S.Value,first: S.Value,a: S.Value) -> S.Value:
  S.bind(first,+j => V.pass(again(m,loop(m,s,g,env,r,j,a))))

def tagged(+m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value,+n: S.Value) -> S.Value:
  S.chain(S.chain(N.region(m,env,r,i),
      +x => S.bind(S.second(x),+q => V.pair(S.binary(S.SignedGt{},S.Exact{},S.first(x),S.word(0n)),q))),
    +x => S.bind(S.second(x),+q => S.choose(S.first(x),
      V.pair(S.calculate(S.Plus{},False{},F.policy(m),n,S.word(8n)),q),V.pair(n,q))))

# An enum adds its tag offset and the pointer of its region.
def payload(+m: F.Mode,env: G.Env,+i: S.Value,+v: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.bind(S.first(x),+n =>
    S.bind(S.calculate(S.Plus{},False{},F.policy(m),V.column(r,5n,v,11n),n),+k =>
      V.pass(tagged(m,G.Bind{BND.at(2n),k,G.Bind{BND.at(162n),n,G.Bind{BND.at(0n),r,G.Bind{BND.at(167n),x,env}}}},r,i,k))))))

def head(+r: S.Value,+v: S.Value) -> S.Value:
  V.column(r,4n,V.column(r,5n,v,3n),4n)

def variants(+m: F.Mode,s: S.Schedule,+env: G.Env,+r: S.Value,+v: S.Value,+i: S.Value,first: S.Value) -> S.Value:
  S.bind(first,+j => payload(m,G.Bind{BND.at(163n),j,env},i,v,again(m,loop(m,s,R.Payloads{},env,r,j,S.word(0n)))))

def aggregate(+m: F.Mode,+s: S.Schedule,+env: G.Env,+r: S.Value,+v: S.Value,+i: S.Value) -> S.Value:
  +k = V.column(r,5n,v,0n)
  +ok = S.binary(S.SignedGe{},S.Exact{},V.column(r,5n,v,3n),S.word(0n))
  S.choose(V.both(V.eq(k,8n),ok),S.bind(V.column(r,5n,v,7n),+n => scan(m,s,R.Record{},G.Bind{BND.at(2n),n,env},r,head(r,v),n)),
    S.choose(V.eq(k,13n),scan(m,s,R.Items{},env,r,V.column(r,5n,v,4n),S.word(0n)),
      S.choose(V.both(V.eq(k,9n),ok),variants(m,s,G.Bind{BND.at(162n),S.word(0n),env},r,v,i,head(r,v)),V.pair(V.column(r,5n,v,7n),r))))

def last(+m: F.Mode,s: S.Schedule,env: G.Env,+r: S.Value,+v: S.Value) -> S.Value:
  S.chain(V.pair(S.word(8n),r),+x => S.bind(S.second(x),+q =>
    S.chain(V.ask(m,s,G.Bind{BND.at(0n),q,G.Bind{BND.at(146n),x,env}},q,S.widen32(V.column(q,4n,V.column(q,5n,v,16n),10n))),
      +y => S.bind(S.second(y),+o => V.pair(S.calculate(S.Plus{},False{},F.policy(m),S.first(x),S.first(y)),o)))))

def relative(+m: F.Mode,s: S.Schedule,t: S.Schedule,+env: G.Env,+v: S.Value,+i: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.choose(S.first(x),last(m,s,G.Bind{BND.at(0n),r,G.Bind{BND.at(145n),x,env}},r,v),
    aggregate(m,t,G.Bind{BND.at(0n),r,G.Bind{BND.at(145n),x,env}},r,v,i))))

def choose(+m: F.Mode,s: S.Schedule,+t: S.Schedule,+env: G.Env,+r: S.Value,+i: S.Value,+v: S.Value) -> S.Value:
  V.pass(S.choose(N.root(m,env,r,i),scan(m,t,R.Owner{},env,r,head(r,v),S.word(0n)),relative(m,s,t,env,v,i,N.tail(m,env,r,i))))

def self(+m: F.Mode,s: S.Schedule,t: S.Schedule,+env: G.Env,+i: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.choose(S.first(x),V.pair(S.word(32n),r),
    S.bind(S.bind(i,+at => S.second(V.pair(S.apply(~S.index,S.member(r,5n),at),at))),
      +v => choose(m,s,t,G.Bind{BND.at(59n),v,G.Bind{BND.at(0n),r,G.Bind{BND.at(58n),x,env}}},r,i,v)))))

def image(+m: F.Mode,s: S.Schedule,t: S.Schedule,+env: G.Env,+i: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.choose(S.first(x),V.pair(S.word(24n),r),
    self(m,s,t,G.Bind{BND.at(0n),r,G.Bind{BND.at(41n),x,env}},i,N.run(m,G.Bind{BND.at(0n),r,G.Bind{BND.at(41n),x,env}},r,i)))))

def save(+m: F.Mode,+env: G.Env,+i: Nat,body: S.Value) -> S.Value:
  S.chain(body,+a => S.bind(S.second(a),+r => S.bind(S.first(a),+w =>
    Y.put(i,N.prepare(m,G.Bind{BND.at(2n),w,G.Bind{BND.at(0n),r,G.Bind{BND.at(172n),a,env}}},r,S.word(i)),w))))

def base(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,env: G.Env) -> G.Env:
  G.Bind{BND.at(2n),S.word(0n),G.Bind{BND.at(1n),S.word(i),G.Bind{BND.at(0n),V.receiver(xs,ys),env}}}

def work(+m: F.Mode,+s: S.Schedule,t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  image(m,s,S.Visit{s,t},base(xs,ys,i,env),S.word(i),N.image(m,base(xs,ys,i,env),V.receiver(xs,ys),S.word(i)))
