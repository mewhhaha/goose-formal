import Base
import ./BINDINGS.bend as BND
import ./FrameBody.bend as E
import ./FrameCacheSource.bend as Y
import ./FrameCalls.bend as N
import ./FrameCode.bend as F
import ./FrameRule.bend as R
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailRule.bend as U

# The source body with all of its nested code opaque. Lining it up with the
# concrete code in place would run every callee on both sides.
type Parts is Data:
  Parts{image: G.Expr, run: G.Expr, root: G.Expr, tail: G.Expr, region: G.Expr, prepare: G.Expr,
        last: G.Expr, a: G.Expr, b: G.Expr, c: G.Expr, d: G.Expr}

def image(q: Parts) -> G.Expr:
  match q:
    case Parts{x,_,_,_,_,_,_,_,_,_,_}: x

def run(q: Parts) -> G.Expr:
  match q:
    case Parts{_,x,_,_,_,_,_,_,_,_,_}: x

def root(q: Parts) -> G.Expr:
  match q:
    case Parts{_,_,x,_,_,_,_,_,_,_,_}: x

def tail(q: Parts) -> G.Expr:
  match q:
    case Parts{_,_,_,x,_,_,_,_,_,_,_}: x

def region(q: Parts) -> G.Expr:
  match q:
    case Parts{_,_,_,_,x,_,_,_,_,_,_}: x

def prepare(q: Parts) -> G.Expr:
  match q:
    case Parts{_,_,_,_,_,x,_,_,_,_,_}: x

def last(q: Parts) -> G.Expr:
  match q:
    case Parts{_,_,_,_,_,_,x,_,_,_,_}: x

def field(q: Parts,g: R.Group) -> G.Expr:
  match q g:
    case Parts{_,_,_,_,_,_,_,x,_,_,_} R.Owner{}: x
    case Parts{_,_,_,_,_,_,_,_,x,_,_} R.Record{}: x
    case Parts{_,_,_,_,_,_,_,_,_,x,_} R.Items{}: x
    case Parts{_,_,_,_,_,_,_,_,_,_,x} R.Payloads{}: x

def call(+p: S.Policy,owner: Nat,id: Nat,e: G.Expr,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,G.execute(e,G.Bind{id,i,G.Bind{owner,r,env}},p)))

def ask(+p: S.Policy,z: Parts,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,G.execute(last(z),G.Bind{BND.at(1n),i,G.Bind{BND.at(0n),r,env}},p)))

def loop(+p: S.Policy,+z: Parts,+g: R.Group,env: G.Env,j: S.Value) -> S.Value:
  G.execute(field(z,g),G.Bind{F.cursor(g),j,env},p)

def scan(+p: S.Policy,+z: Parts,g: R.Group,env: G.Env,r: S.Value,first: S.Value,a: S.Value) -> S.Value:
  S.bind(first,+j => V.pass(loop(p,z,g,env,j)))

def tagged(+p: S.Policy,+z: Parts,env: G.Env,+r: S.Value,+i: S.Value,+n: S.Value) -> S.Value:
  S.chain(S.chain(call(p,BND.at(102n),BND.at(103n),region(z),env,r,i),
      +x => S.bind(S.second(x),+q => V.pair(S.binary(S.SignedGt{},S.Exact{},S.first(x),S.word(0n)),q))),
    +x => S.bind(S.second(x),+q => S.choose(S.first(x),
      V.pair(S.calculate(S.Plus{},False{},p,n,S.word(8n)),q),V.pair(n,q))))

# An enum adds its tag offset and the pointer of its region.
def payload(+p: S.Policy,+z: Parts,env: G.Env,+i: S.Value,+v: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.bind(S.first(x),+n =>
    S.bind(S.calculate(S.Plus{},False{},p,V.column(r,5n,v,11n),n),+k =>
      V.pass(tagged(p,z,G.Bind{BND.at(2n),k,G.Bind{BND.at(162n),n,G.Bind{BND.at(0n),r,G.Bind{BND.at(167n),x,env}}}},r,i,k))))))

def variants(+p: S.Policy,+z: Parts,+env: G.Env,+r: S.Value,+v: S.Value,+i: S.Value,first: S.Value) -> S.Value:
  S.bind(first,+j => payload(p,z,G.Bind{BND.at(163n),j,env},i,v,loop(p,z,R.Payloads{},env,j)))

def aggregate(+p: S.Policy,+z: Parts,+env: G.Env,+r: S.Value,+v: S.Value,+i: S.Value) -> S.Value:
  +k = V.column(r,5n,v,0n)
  +ok = S.binary(S.SignedGe{},S.Exact{},V.column(r,5n,v,3n),S.word(0n))
  S.choose(V.both(V.eq(k,8n),ok),S.bind(V.column(r,5n,v,7n),+n => scan(p,z,R.Record{},G.Bind{BND.at(2n),n,env},r,E.head(r,v),n)),
    S.choose(V.eq(k,13n),scan(p,z,R.Items{},env,r,V.column(r,5n,v,4n),S.word(0n)),
      S.choose(V.both(V.eq(k,9n),ok),variants(p,z,G.Bind{BND.at(162n),S.word(0n),env},r,v,i,E.head(r,v)),V.pair(V.column(r,5n,v,7n),r))))

def ending(+p: S.Policy,+z: Parts,env: G.Env,+r: S.Value,+v: S.Value) -> S.Value:
  S.chain(V.pair(S.word(8n),r),+x => S.bind(S.second(x),+q =>
    S.chain(ask(p,z,G.Bind{BND.at(0n),q,G.Bind{BND.at(146n),x,env}},q,S.widen32(V.column(q,4n,V.column(q,5n,v,16n),10n))),
      +y => S.bind(S.second(y),+o => V.pair(S.calculate(S.Plus{},False{},p,S.first(x),S.first(y)),o)))))

def relative(+p: S.Policy,+z: Parts,+env: G.Env,+v: S.Value,+i: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.choose(S.first(x),ending(p,z,G.Bind{BND.at(0n),r,G.Bind{BND.at(145n),x,env}},r,v),
    aggregate(p,z,G.Bind{BND.at(0n),r,G.Bind{BND.at(145n),x,env}},r,v,i))))

def choose(+p: S.Policy,+z: Parts,+env: G.Env,+r: S.Value,+i: S.Value,+v: S.Value) -> S.Value:
  V.pass(S.choose(call(p,BND.at(23n),BND.at(24n),root(z),env,r,i),scan(p,z,R.Owner{},env,r,E.head(r,v),S.word(0n)),relative(p,z,env,v,i,call(p,BND.at(67n),BND.at(68n),tail(z),env,r,i))))

def self(+p: S.Policy,+z: Parts,+env: G.Env,+i: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.choose(S.first(x),V.pair(S.word(32n),r),
    S.bind(S.bind(i,+at => S.second(V.pair(S.apply(~S.index,S.member(r,5n),at),at))),
      +v => choose(p,z,G.Bind{BND.at(59n),v,G.Bind{BND.at(0n),r,G.Bind{BND.at(58n),x,env}}},r,i,v)))))

def imaged(+p: S.Policy,+z: Parts,+env: G.Env,+i: S.Value,w: S.Value) -> S.Value:
  S.chain(w,+x => S.bind(S.second(x),+r => S.choose(S.first(x),V.pair(S.word(24n),r),
    self(p,z,G.Bind{BND.at(0n),r,G.Bind{BND.at(41n),x,env}},i,call(p,BND.at(42n),BND.at(43n),run(z),G.Bind{BND.at(0n),r,G.Bind{BND.at(41n),x,env}},r,i)))))

def save(+p: S.Policy,+z: Parts,+env: G.Env,+i: Nat,body: S.Value) -> S.Value:
  S.chain(body,+a => S.bind(S.second(a),+r => S.bind(S.first(a),+w =>
    Y.put(i,call(p,BND.at(31n),BND.at(32n),prepare(z),G.Bind{BND.at(2n),w,G.Bind{BND.at(0n),r,G.Bind{BND.at(172n),a,env}}},r,S.word(i)),w))))

def work(+p: S.Policy,+z: Parts,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  imaged(p,z,E.base(xs,ys,i,env),S.word(i),call(p,BND.at(3n),BND.at(4n),image(z),E.base(xs,ys,i,env),V.receiver(xs,ys),S.word(i)))

def whole(q: Parts) -> G.Expr:
  match q:
    case Parts{im,rn,ro,ta,wi,pr,la,a,b,c,d}: G.Block{F.region(im,rn,ro,ta,wi,pr,la,a,b,c,d)}

def shaped(+p: S.Policy,+im: G.Expr,+rn: G.Expr,+ro: G.Expr,+ta: G.Expr,+wi: G.Expr,+pr: G.Expr,+la: G.Expr,
           +a: G.Expr,+b: G.Expr,+c: G.Expr,+d: G.Expr,
           +env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.execute(whole(Parts{im,rn,ro,ta,wi,pr,la,a,b,c,d}),G.Bind{BND.at(1n),S.word(i),G.Bind{BND.at(0n),V.receiver(xs,ys),env}},p) ==
   Y.begin(p,xs,ys,i,save(p,Parts{im,rn,ro,ta,wi,pr,la,a,b,c,d},E.base(xs,ys,i,env),i,
     work(p,Parts{im,rn,ro,ta,wi,pr,la,a,b,c,d},env,xs,ys,i))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def parts(+c: U.Mode,+n: Nat,+l: Nat,+s: S.Schedule,+t: S.Schedule) -> Parts:
  Parts{F.callee(c,n,l,BND.call(1n),BND.frame_image()),F.callee(c,n,l,BND.call(9n),BND.frame_run()),F.callee(c,n,l,BND.call(5n),BND.frame_root()),
    F.callee(c,n,l,BND.call(12n),BND.frame_tail()),F.callee(c,n,l,BND.call(15n),BND.frame_width()),F.callee(c,n,l,BND.call(7n),BND.frame_prepare()),
    F.expand(c,n,l,s,R.Owner{}),F.expand(c,n,l,S.Visit{s,t},R.Owner{}),F.expand(c,n,l,S.Visit{s,t},R.Record{}),
    F.expand(c,n,l,S.Visit{s,t},R.Items{}),F.expand(c,n,l,S.Visit{s,t},R.Payloads{})}

def named(+c: U.Mode,+n: Nat,+l: Nat,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {Y.begin(U.policy(c),xs,ys,i,save(U.policy(c),parts(c,n,l,s,t),E.base(xs,ys,i,env),i,work(U.policy(c),parts(c,n,l,s,t),env,xs,ys,i))) ==
   Y.begin(U.policy(c),xs,ys,i,E.save(F.Source{c,n,l},E.base(xs,ys,i,env),i,E.work(F.Source{c,n,l},s,t,env,xs,ys,i))) : S.Value}:
  {==}

def entered(+c: U.Mode,+n: Nat,+l: Nat,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {V.call(F.Source{c,n,l},S.Query{S.Visit{s,t}},env,xs,ys,S.word(i)) ==
   G.execute(whole(parts(c,n,l,s,t)),G.Bind{BND.at(1n),S.word(i),G.Bind{BND.at(0n),V.receiver(xs,ys),env}},U.policy(c)) : S.Value}:
  {==}

def aligned(+m: F.Mode,+s: S.Schedule,+t: S.Schedule,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {V.call(m,S.Query{S.Visit{s,t}},env,xs,ys,S.word(i)) ==
   Y.begin(F.policy(m),xs,ys,i,E.save(m,E.base(xs,ys,i,env),i,E.work(m,s,t,env,xs,ys,i))) : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{+c,+n,+l}:
      +z = parts(c,n,l,s,t)
      +run = G.execute(whole(z),G.Bind{BND.at(1n),S.word(i),G.Bind{BND.at(0n),V.receiver(xs,ys),env}},U.policy(c))
      +shape = Y.begin(U.policy(c),xs,ys,i,save(U.policy(c),z,E.base(xs,ys,i,env),i,work(U.policy(c),z,env,xs,ys,i)))
      +goal = Y.begin(U.policy(c),xs,ys,i,E.save(F.Source{c,n,l},E.base(xs,ys,i,env),i,E.work(F.Source{c,n,l},s,t,env,xs,ys,i)))
      Equal.trans(S.Value,V.call(F.Source{c,n,l},S.Query{S.Visit{s,t}},env,xs,ys,S.word(i)),run,goal,
        entered(c,n,l,s,t,env,xs,ys,i),
        Equal.trans(S.Value,run,shape,goal,
          shaped(U.policy(c),F.callee(c,n,l,BND.call(1n),BND.frame_image()),F.callee(c,n,l,BND.call(9n),BND.frame_run()),F.callee(c,n,l,BND.call(5n),BND.frame_root()),
            F.callee(c,n,l,BND.call(12n),BND.frame_tail()),F.callee(c,n,l,BND.call(15n),BND.frame_width()),F.callee(c,n,l,BND.call(7n),BND.frame_prepare()),
            F.expand(c,n,l,s,R.Owner{}),F.expand(c,n,l,S.Visit{s,t},R.Owner{}),F.expand(c,n,l,S.Visit{s,t},R.Record{}),
            F.expand(c,n,l,S.Visit{s,t},R.Items{}),F.expand(c,n,l,S.Visit{s,t},R.Payloads{}),env,xs,ys,i),
          named(c,n,l,s,t,env,xs,ys,i)))
